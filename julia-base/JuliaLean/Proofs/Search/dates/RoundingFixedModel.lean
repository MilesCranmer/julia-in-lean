import JuliaLean.stdlib.Dates.src.rounding

namespace JuliaLean.Proofs.Search.dates.RoundingFixed
open JuliaLean JuliaLean.Dates

inductive TimeUnit where
  | hour | minute | second | millisecond | microsecond | nanosecond
  deriving Repr, DecidableEq

/-- Specializations of stdlib/Dates/src/periods.jl:395-419.
```
function define_conversions(periods)
    for i = eachindex(periods)
        T, n = periods[i]
        N = Int64(1)
        for j = (i - 1):-1:firstindex(periods)
            Tc, nc = periods[j]
            N *= nc
            vmax = typemax(Int64) ÷ N
            vmin = typemin(Int64) ÷ N
            @eval function Base.convert(::Type{$T}, x::$Tc)
                $vmin ≤ value(x) ≤ $vmax || throw(InexactError(:convert, $T, x))
                return $T(value(x) * $N)
            end
        end
        N = n
        for j = (i + 1):lastindex(periods)
            Tc, nc = periods[j]
            @eval Base.convert(::Type{$T}, x::$Tc) = $T(divexact(value(x), $N))
            @eval Base.promote_rule(::Type{$T}, ::Type{$Tc}) = $Tc
            N *= nc
        end
    end
end
define_conversions([(:Week, 7), (:Day, 24), (:Hour, 60), (:Minute, 60), (:Second, 1000),
                    (:Millisecond, 1000), (:Microsecond, 1000), (:Nanosecond, 1)])
```
-/
def scaleUpChecked (p : I) (factor : Int) : Jl I :=
  let vmin := (-9223372036854775808 : Int).tdiv factor
  let vmax := (9223372036854775807 : Int).tdiv factor
  if vmin ≤ p.val ∧ p.val ≤ vmax then .ok (p * i factor)
  else .error (.inexactError "convert")

/-- stdlib/Dates/src/periods.jl:384-388.
```
function divexact(x, y)
    q, r = divrem(x, y)
    r == 0 || throw(InexactError(:divexact, Int, x/y))
    return q
end
```
-/
def scaleDownExact (p : I) (factor : Int) : Jl I :=
  let q := qdiv p factor
  let r := qrem p factor
  if r.val = 0 then .ok q else .error (.inexactError "divexact")

/-- Generated Nanosecond conversion cases from periods.jl:395-419, quoted above. -/
def toNanoseconds (u : TimeUnit) (p : I) : Jl I :=
  match u with
  | .hour => scaleUpChecked p 3600000000000
  | .minute => scaleUpChecked p 60000000000
  | .second => scaleUpChecked p 1000000000
  | .millisecond => scaleUpChecked p 1000000
  | .microsecond => scaleUpChecked p 1000
  | .nanosecond => .ok p

/-- Generated Millisecond conversion cases from periods.jl:395-419, quoted above. -/
def toMilliseconds (u : TimeUnit) (p : I) : Jl I :=
  match u with
  | .hour => scaleUpChecked p 3600000
  | .minute => scaleUpChecked p 60000
  | .second => scaleUpChecked p 1000
  | .millisecond => .ok p
  | .microsecond => scaleDownExact p 1000
  | .nanosecond => scaleDownExact p 1000000

/-- stdlib/Dates/src/rounding.jl:5.
```
const DATETIMEEPOCH = value(DateTime(0))
```
-/
def dateTimeEpoch : I := i (-31536000000)

/-- stdlib/Dates/src/rounding.jl:7-8,66-70.
```
const WEEKEPOCH = value(Date(0, 1, 3))
function Base.floor(dt::Date, p::Week)
    value(p) < 1 && throw(DomainError(p))
    days = value(dt) - WEEKEPOCH
    days = days - mod(days, value(Day(p)))
    return Date(UTD(WEEKEPOCH + Int64(days)))
end
```
-/
def floorWeek (d p : I) : Jl I := do
  if p.val < 1 then throw (.domainError "precision")
  let days := d - i (-363)
  let quantum ← scaleUpChecked p 7
  pure (i (-363) + (days - qmod days quantum.val))

/-- stdlib/Dates/src/rounding.jl:61-63.
```
function Base.floor(dt::Date, p::Quarter)
    return floor(dt, Month(p))
end
```
-/
def floorQuarter (d p : I) : Jl I := do
  let months ← scaleUpChecked p 3
  floorMonth d months

/-- stdlib/Dates/src/rounding.jl:27,43,81-85.
```
epochms2datetime(i) = DateTime(UTM(DATETIMEEPOCH + Int64(i)))
datetime2epochms(dt::DateTime) = value(dt) - DATETIMEEPOCH
function Base.floor(dt::DateTime, p::TimePeriod)
    value(p) < 1 && throw(DomainError(p))
    milliseconds = datetime2epochms(dt)
    return epochms2datetime(milliseconds - mod(milliseconds, value(Millisecond(p))))
end
```
-/
def floorDateTime (d : I) (u : TimeUnit) (p : I) : Jl I := do
  if p.val < 1 then throw (.domainError "precision")
  let milliseconds := d - dateTimeEpoch
  let quantum ← toMilliseconds u p
  pure (dateTimeEpoch + (milliseconds - qmod milliseconds quantum.val))

/-- stdlib/Dates/src/rounding.jl:87-91, types.jl:191.
```
function Base.floor(t::Time, p::TimePeriod)
    value(p) < 1 && throw(DomainError(p))
    nanoseconds = value(t)
    return Time(Nanosecond(nanoseconds - mod(nanoseconds, value(Nanosecond(p)))))
end
Time(instant::Nanosecond) = new(mod(instant, 86400000000000))
```
The final constructor's normalization is the supplied `timeOfNs` model.
-/
def floorTime (d : I) (u : TimeUnit) (p : I) : Jl I := do
  if p.val < 1 then throw (.domainError "precision")
  let quantum ← toNanoseconds u p
  pure (timeOfNs (d - qmod d quantum.val))

/-- stdlib/Dates/src/rounding.jl:233-236, arithmetic.jl:83.
```
function Base.ceil(dt::TimeType, p::Period)
    f = floor(dt, p)
    return (dt == f) ? f : f + p
end
(+)(x::DateTime, y::Period) = return DateTime(UTM(value(x) + toms(y)))
```
After successful floor the fixed period is an exact millisecond count; `toms`
therefore has that same count, including Microsecond/Nanosecond exact conversions.
-/
def ceilDateTime (d : I) (u : TimeUnit) (p : I) : Jl I := do
  let f ← floorDateTime d u p
  if d = f then pure f
  else
    let quantum ← toMilliseconds u p
    pure (f + quantum)

/-- stdlib/Dates/src/rounding.jl:233-236, arithmetic.jl:85.
```
function Base.ceil(dt::TimeType, p::Period)
    f = floor(dt, p)
    return (dt == f) ? f : f + p
end
(+)(x::Time, y::TimePeriod) = return Time(Nanosecond(value(x) + tons(y)))
```
Successful floor has already checked the Nanosecond conversion.
-/
def ceilTime (d : I) (u : TimeUnit) (p : I) : Jl I := do
  let f ← floorTime d u p
  if d = f then pure f
  else
    let quantum ← toNanoseconds u p
    pure (timeOfNs (f + quantum))

/-- stdlib/Dates/src/rounding.jl:273-276,312-315.
```
function floorceil(dt::TimeType, p::Period)
    f = floor(dt, p)
    return f, (dt == f) ? f : f + p
end
function Base.round(dt::TimeType, p::Period, r::RoundingMode{:NearestTiesUp})
    f, c = floorceil(dt, p)
    return (dt - f) < (c - dt) ? f : c
end
```
-/
def roundDateTime (d : I) (u : TimeUnit) (p : I) : Jl I := do
  let f ← floorDateTime d u p
  let c ← if d = f then pure f else do
    let quantum ← toMilliseconds u p
    pure (f + quantum)
  pure (if d - f < c - d then f else c)

/-- The same source methods, rounding.jl:273-276,312-315, specialized to Time. -/
def roundTime (d : I) (u : TimeUnit) (p : I) : Jl I := do
  let f ← floorTime d u p
  let c ← if d = f then pure f else do
    let quantum ← toNanoseconds u p
    pure (timeOfNs (f + quantum))
  pure (if d - f < c - d then f else c)

end JuliaLean.Proofs.Search.dates.RoundingFixed
