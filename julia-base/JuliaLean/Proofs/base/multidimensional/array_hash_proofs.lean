import JuliaLean.Proofs.base.multidimensional.except_decidability

namespace JuliaLean.Proofs.base.multidimensional
open JuliaLean JuliaLean.base.multidimensional
open AliasData
/-! Nothing to promise (forwarding, constructor, and display wrappers; all also covered in registered properties):
- `cartesianInner@77` (`CartesianIndex{N}(index::NTuple{N,Integer}) where {N} = new(index)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianTuple@80` (`CartesianIndex(index::NTuple{N,Integer}) where {N} = CartesianIndex{N}(index)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianVarargs@81` (`CartesianIndex(index::Integer...) = CartesianIndex(index)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianSizedVarargs@82` (`CartesianIndex{N}(index::Vararg{Integer,N}) where {N} = CartesianIndex{N}(index)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianPad@84` (`CartesianIndex{N}(index::Tuple) where {N} = CartesianIndex{N}(fill_to_length(index, 1, Val(N)))`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianSizedIntegers@85` (`CartesianIndex{N}(index::Integer...) where {N} = CartesianIndex{N}(index)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianDefault@86` (`CartesianIndex{N}() where {N} = CartesianIndex{N}(())`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianIdentity@88` (`CartesianIndex{N}(index::CartesianIndex{N}) where {N} = index`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianMixed@89` (`CartesianIndex(index::Union{Integer, CartesianIndex}...) = CartesianIndex(flatten(index))`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `flattenEmpty@90` (`flatten(::Tuple{}) = ()`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `flattenSingle@91` (`flatten(I::Tuple{Any}) = Tuple(I[1])`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `flattenCons@92` (`@inline flatten(I::Tuple) = (Tuple(I[1])..., flatten(tail(I))...)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianMixedTuple@93` (`CartesianIndex(index::Tuple{Vararg{Union{Integer, CartesianIndex}}}) = CartesianIndex(index...)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `showCartesian@94` (`function show(io::IO, i::CartesianIndex)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianLength@101` (`length(::CartesianIndex{N}) where {N} = N`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianTypeLength@102` (`length(::Type{CartesianIndex{N}}) where {N} = N`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianGetindex@105` (`getindex(index::CartesianIndex, i::Integer) = index.I[i]`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianFirstindex@106` (`firstindex(index::CartesianIndex) = firstindex(index.I)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianLastindex@107` (`lastindex(index::CartesianIndex) = lastindex(index.I)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `arrayGetCartesian@108` (`Base.get(A::AbstractArray, I::CartesianIndex, default) = get(A, I.I, default)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianEltype@109` (`eltype(::Type{T}) where {T<:CartesianIndex} = eltype(fieldtype(T, :I))`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianToTuple@112` (`Tuple(index::CartesianIndex) = index.I`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianSetindex@114` (`Base.setindex(x::CartesianIndex,i,j) = CartesianIndex(Base.setindex(Tuple(x),i,j))`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianEq@117` (`Base.:(==)(a::CartesianIndex{N}, b::CartesianIndex{N}) where N = a.I == b.I`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianZeroValue@120` (`zero(::CartesianIndex{N}) where {N} = zero(CartesianIndex{N})`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianZeroType@121` (`zero(::Type{CartesianIndex{N}}) where {N} = CartesianIndex(ntuple(Returns(0), Val(N)))`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianOneValue@122` (`oneunit(::CartesianIndex{N}) where {N} = oneunit(CartesianIndex{N})`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianOneType@123` (`oneunit(::Type{CartesianIndex{N}}) where {N} = CartesianIndex(ntuple(Returns(1), Val(N)))`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianPos@126` (`@inline (+)(index::CartesianIndex) = index`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianNeg@127` (`@inline (-)(index::CartesianIndex{N}) where {N} =`): covered in `multidimensional-cartesian-neg-involutive`.
- `cartesianAdd@129` (`@inline (+)(index1::CartesianIndex{N}, index2::CartesianIndex{N}) where {N} =`): covered in `multidimensional-cartesian-add-commutes, multidimensional-cartesian-algebra-and-hash`.
- `cartesianSub@131` (`@inline (-)(index1::CartesianIndex{N}, index2::CartesianIndex{N}) where {N} =`): covered in `multidim-circshift-formula, multidim-circcopy-nonempty, multidimensional-cartesian-algebra-and-hash`.
- `cartesianMin@133` (`@inline min(index1::CartesianIndex{N}, index2::CartesianIndex{N}) where {N} =`): covered in `multidimensional-cartesian-minmax-commute`.
- `cartesianMax@135` (`@inline max(index1::CartesianIndex{N}, index2::CartesianIndex{N}) where {N} =`): covered in `multidimensional-cartesian-minmax-commute`.
- `cartesianScaleLeft@138` (`@inline (*)(a::Integer, index::CartesianIndex{N}) where {N} = CartesianIndex{N}(map(x->a*x, index.I))`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianScaleRight@139` (`@inline (*)(index::CartesianIndex, a::Integer) = *(a,index)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianIsless@142` (`isless(I1::CartesianIndex{N}, I2::CartesianIndex{N}) where {N} = isless(reverse(I1.I), reverse(I2.I))`): covered in `multidim-cartesian-isless`.
- `cartesianConvertNumber@145` (`convert(::Type{T}, index::CartesianIndex{1}) where {T<:Number} = convert(T, index[1])`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianConvertTuple@146` (`convert(::Type{T}, index::CartesianIndex) where {T<:Tuple} = convert(T, index.I)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianHash@150` (`function Base.hash(ci::CartesianIndex, h::UInt)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `nextindCartesian@159` (`function Base.nextind(a::AbstractArray{<:Any,N}, i::CartesianIndex{N}) where {N}`): covered in `multidimensional-cartesian-iteration-and-split`.
- `previndCartesian@165` (`function Base.prevind(a::AbstractArray{<:Any,N}, i::CartesianIndex{N}) where {N}`): covered in `multidimensional-cartesian-iteration-and-split`.
- `ind2subCartesian@172` (`Base._ind2sub(t::Tuple, ind::CartesianIndex) = Tuple(ind)`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianIterateDisabled@176` (`Base.iterate(::CartesianIndex) =`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianRangeLengthDisabled@180` (`Base.range_start_step_length(start::CartesianIndex, step::CartesianIndex, len::Integer) =`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `showCartesianStepRange@187` (`function show(io::IO, r::StepRangeLen{<:CartesianIndex})`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianRangeContainsWrongRank@192` (`Base.in(x::CartesianIndex, r::AbstractRange{<:CartesianIndex}) = false`): covered in `multidimensional-cartesian-algebra-and-hash`.
- `cartesianRangeContains@193` (`function Base.in(x::CartesianIndex{N}, r::AbstractRange{CartesianIndex{N}}) where {N}`): covered in `multidimensional-index-traits-and-queries`.
- `cartesianIndicesEmpty@298` (`CartesianIndices(::Tuple{}) = CartesianIndices{0,typeof(())}(())`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesRanges@299` (`function CartesianIndices(inds::NTuple{N,OrdinalRange{<:Integer, <:Integer}}) where {N}`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesIndex@304` (`CartesianIndices(index::CartesianIndex) = CartesianIndices(index.I)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesMixed@305` (`CartesianIndices(inds::NTuple{N,Union{<:Integer,OrdinalRange{<:Integer}}}) where {N} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesArray@308` (`CartesianIndices(A::AbstractArray) = CartesianIndices(axes(A))`): covered in `multidimensional-cartesian-indices-and-regions`.
- `convert2indBool@310` (`_convert2ind(sz::Bool) = Base.OneTo(Int8(sz))`): covered in `multidimensional-cartesian-indices-and-regions`.
- `convert2indInteger@311` (`_convert2ind(sz::Integer) = Base.oneto(sz)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `convert2indUnitRange@312` (`_convert2ind(sz::AbstractUnitRange) = first(sz):last(sz)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `convert2indOrdinal@313` (`_convert2ind(sz::OrdinalRange) = first(sz):step(sz):last(sz)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `showCartesianIndices@315` (`function show(io::IO, iter::CartesianIndices)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `xformIndex@320` (`_xform_index(i) = i`): covered in `multidimensional-cartesian-indices-and-regions`.
- `xformOneTo@321` (`_xform_index(i::OneTo) = i.stop`): covered in `multidimensional-cartesian-indices-and-regions`.
- `showCartesianIndicesPlain@322` (`show(io::IO, ::MIME"text/plain", iter::CartesianIndices) = show(io, iter)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianColon@350` (`(:)(I::CartesianIndex{N}, J::CartesianIndex{N}) where N =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianStepColon@352` (`(:)(I::CartesianIndex{N}, S::CartesianIndex{N}, J::CartesianIndex{N}) where N =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesPromote@355` (`promote_rule(::Type{CartesianIndices{N,R1}}, ::Type{CartesianIndices{N,R2}}) where {N,R1,R2} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertEmpty@358` (`convert(::Type{Tuple{}}, R::CartesianIndices{0}) = ()`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertRanges@360` (`@eval convert(::Type{NTuple{N,$RT}}, R::CartesianIndices{N}) where {N} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertAbstractUnit@363` (`convert(::Type{NTuple{N,AbstractUnitRange}}, R::CartesianIndices{N}) where {N} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertUnitInt@365` (`convert(::Type{NTuple{N,UnitRange{Int}}}, R::CartesianIndices{N}) where {N} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertUnit@367` (`convert(::Type{NTuple{N,UnitRange}}, R::CartesianIndices{N}) where {N} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertVarargAbstractUnitInt@369` (`convert(::Type{Tuple{Vararg{AbstractUnitRange{Int}}}}, R::CartesianIndices{N}) where {N} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertVarargAbstractUnit@371` (`convert(::Type{Tuple{Vararg{AbstractUnitRange}}}, R::CartesianIndices) =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertVarargUnitInt@373` (`convert(::Type{Tuple{Vararg{UnitRange{Int}}}}, R::CartesianIndices{N}) where {N} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvertVarargUnit@375` (`convert(::Type{Tuple{Vararg{UnitRange}}}, R::CartesianIndices) =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesConvert@378` (`convert(::Type{CartesianIndices{N,R}}, inds::CartesianIndices{N}) where {N,R} =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesEq@382` (`Base.:(==)(a::CartesianIndices{N}, b::CartesianIndices{N}) where N =`): covered in `multidim-cartesianindices-empty-eq, multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesEqWrongRank@384` (`Base.:(==)(a::CartesianIndices, b::CartesianIndices) = false`): covered in `multidim-cartesianindices-empty-eq, multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesAxes@387` (`Base.axes(iter::CartesianIndices{N,R}) where {N,R} = map(Base.axes1, iter.indices)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesHasOffset@388` (`Base.has_offset_axes(iter::CartesianIndices) = Base.has_offset_axes(iter.indices...)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesIsassigned@389` (`@propagate_inbounds function isassigned(iter::CartesianIndices{N,R}, I::Vararg{Int, N}) where {N,R}`): covered in `multidimensional-index-traits-and-queries`.
- `cartesianIndicesGetindexZero@397` (`@inline function Base.getindex(iter::CartesianIndices{0,R}) where {R}`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesGetindex@400` (`@inline function Base.getindex(iter::CartesianIndices{N,R}, I::Vararg{Int, N}) where {N,R}`): covered in `multidim-circshift-formula, multidim-circcopy-nonempty`.
- `cartesianIndicesGetindexRanges@413` (`@inline function Base.getindex(iter::CartesianIndices{N,R},`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesGetindexRegion@421` (`@propagate_inbounds function Base.getindex(iter::CartesianIndices{N},`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesGetindexZeroRegion@425` (`@inline Base.getindex(iter::CartesianIndices{0}, ::CartesianIndices{0}) = iter`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesViewRanges@428` (`@propagate_inbounds function Base.view(c::CartesianIndices{N}, r::Vararg{Union{OrdinalRange{<:Integer, <:Integer}, Colon},N}) where {N}`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesViewRegion@431` (`@propagate_inbounds function Base.view(c::CartesianIndices{N}, C::CartesianIndices{N}) where {N}`): covered in `multidimensional-cartesian-indices-and-regions`.
- `eachindexCartesian@435` (`eachindex(::IndexCartesian, A::AbstractArray) = CartesianIndices(axes(A))`): covered in `multidimensional-cartesian-indices-and-regions`.
- `eachindexCartesianMany@437` (`@inline function eachindex(::IndexCartesian, A::AbstractArray, B::AbstractArray...)`): covered in `multidimensional-index-traits-and-queries`.
- `cartesianIterateFirst@445` (`@inline function iterate(iter::CartesianIndices)`): covered in `multidim-cartesian-iterate`.
- `cartesianIterateNext@452` (`@inline function iterate(iter::CartesianIndices, state::CartesianIndex)`): covered in `multidim-cartesian-iterate`.
- `cartesianInc@459` (`@inline function inc(state, indices)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `incEmpty@468` (`__inc(::Tuple{}, ::Tuple{}) = false, ()`): covered in `multidim-cartesian-iterate`.
- `incSingle@469` (`@inline function __inc(state::Tuple{Int}, indices::Tuple{OrdinalRangeInt})`): covered in `multidim-cartesian-iterate`.
- `incCons@475` (`@inline function __inc(state::Tuple{Int,Int,Vararg{Int}}, indices::Tuple{OrdinalRangeInt,OrdinalRangeInt,Vararg{OrdinalRangeInt}})`): covered in `multidim-cartesian-iterate`.
- `cartesianIterateZero@486` (`iterate(iter::CartesianIndices{0}, done::Bool=false) = done ? nothing : (CartesianIndex(), true)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `cartesianIndicesSize@488` (`size(iter::CartesianIndices) = map(length, iter.indices)`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesStep@491` (`Base.step(iter::CartesianIndices) = CartesianIndex(map(step, iter.indices))`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesFirst@493` (`first(iter::CartesianIndices) = CartesianIndex(map(first, iter.indices))`): covered in `multidim-cartesian-iterate, multidim-cartesian-reverse-iterate, multidim-circshift-formula, multidim-circcopy-nonempty`.
- `cartesianIndicesLast@494` (`last(iter::CartesianIndices)  = CartesianIndex(map(last, iter.indices))`): covered in `multidim-cartesian-iterate, multidim-cartesian-reverse-iterate, multidim-circshift-formula, multidim-circcopy-nonempty`.
- `toIndicesCartesianRegion@497` (`@inline function to_indices(A, inds, I::Tuple{CartesianIndices{N}, Vararg}) where N`): covered in `multidimensional-cartesian-indices-and-regions`.
- `toIndicesCartesianRegionZero@502` (`@inline to_indices(A, inds, I::Tuple{CartesianIndices{0}, Vararg}) =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesContainsWrongRank@505` (`@inline in(i::CartesianIndex, r::CartesianIndices) = false`): covered in `multidimensional-cartesian-indices-and-regions`.
- `cartesianIndicesContains@506` (`@inline in(i::CartesianIndex{N}, r::CartesianIndices{N}) where {N} = all(map(in, i.I, r.indices))`): covered in `multidim-circshift-formula, multidim-circcopy-nonempty, multidimensional-index-traits-and-queries`.
- `cartesianIndicesCopy@508` (`copy(iter::CartesianIndices) = iter`): covered in `multidimensional-cartesian-indices-and-regions`.
- `simdOuterZero@510` (`simd_outer_range(iter::CartesianIndices{0}) = iter`): covered in `multidimensional-cartesian-iteration-and-split`.
- `simdOuter@511` (`function simd_outer_range(iter::CartesianIndices)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `simdInnerZero@515` (`simd_inner_length(iter::CartesianIndices{0}, ::CartesianIndex) = 1`): covered in `multidimensional-cartesian-iteration-and-split`.
- `simdInner@516` (`simd_inner_length(iter::CartesianIndices, I::CartesianIndex) = Base.length(iter.indices[1])`): covered in `multidimensional-cartesian-iteration-and-split`.
- `simdIndexZero@518` (`simd_index(iter::CartesianIndices{0}, ::CartesianIndex, I1::Int) = first(iter)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `simdIndex@519` (`@propagate_inbounds simd_index(iter::CartesianIndices, Ilast::CartesianIndex, I1::Int) =`): covered in `multidimensional-cartesian-iteration-and-split`.
- `splitTuple@523` (`@inline function split(t, V::Val)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `split1Cons@527` (`@inline _split1(t, ref) = (t[1], _split1(tail(t), tail(ref))...)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `splitrestCons@528` (`@inline _splitrest(t, ref) = _splitrest(tail(t), tail(ref))`): covered in `multidimensional-cartesian-iteration-and-split`.
- `split1EmptyEmpty@530` (`_split1(::Tuple{}, ::Tuple{}) = ()`): covered in `multidimensional-cartesian-iteration-and-split`.
- `split1EmptyRef@531` (`_split1(::Tuple{}, ref) = ()`): covered in `multidimensional-cartesian-iteration-and-split`.
- `split1TupleEmpty@532` (`_split1(t, ::Tuple{}) = ()`): covered in `multidimensional-cartesian-iteration-and-split`.
- `splitrestEmptyEmpty@533` (`_splitrest(::Tuple{}, ::Tuple{}) = ()`): covered in `multidimensional-cartesian-iteration-and-split`.
- `splitrestTupleEmpty@534` (`_splitrest(t, ::Tuple{}) = t`): covered in `multidimensional-cartesian-iteration-and-split`.
- `splitrestEmptyRef@535` (`_splitrest(::Tuple{}, ref) = ()`): covered in `multidimensional-cartesian-iteration-and-split`.
- `splitCartesian@537` (`@inline function split(I::CartesianIndex, V::Val)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `splitCartesianIndices@541` (`function split(R::CartesianIndices, V::Val)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `reverseCartesianAll@547` (`@inline function Base._reverse(iter::CartesianIndices, ::Colon)`): covered in `multidim-reverse-dims-check`.
- `reverseCartesianDimension@551` (`Base.@constprop :aggressive function Base._reverse(iter::CartesianIndices, dim::Integer)`): covered in `multidim-reverse-dims-check`.
- `reverseCartesianDimensions@558` (`Base.@constprop :aggressive function Base._reverse(iter::CartesianIndices, dims::Tuple{Vararg{Integer}})`): covered in `multidim-reverse-dims-check`.
- `reverseCartesianOneDimension@569` (`Base._reverse(iter::CartesianIndices{1}, dims::Tuple{Integer}) =`): covered in `multidim-reverse-dims-check`.
- `reverseIterateFirst@572` (`@inline function iterate(r::Reverse{<:CartesianIndices})`): covered in `multidim-cartesian-reverse-iterate`.
- `reverseIterateNext@579` (`@inline function iterate(r::Reverse{<:CartesianIndices}, state)`): covered in `multidim-cartesian-reverse-iterate`.
- `cartesianDec@586` (`@inline function dec(state, indices)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `decEmpty@592` (`@inline __dec(::Tuple{}, ::Tuple{}) = false, ()`): covered in `multidim-cartesian-reverse-iterate`.
- `decSingle@593` (`@inline function __dec(state::Tuple{Int}, indices::Tuple{OrdinalRangeInt})`): covered in `multidim-cartesian-reverse-iterate`.
- `decCons@599` (`@inline function __dec(state::Tuple{Int,Int,Vararg{Int}}, indices::Tuple{OrdinalRangeInt,OrdinalRangeInt,Vararg{OrdinalRangeInt}})`): covered in `multidim-cartesian-reverse-iterate`.
- `reverseIterateZero@610` (`iterate(iter::Reverse{<:CartesianIndices{0}}, state=false) = state ? nothing : (CartesianIndex(), true)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `linearIndicesUnit@612` (`function Base.LinearIndices(inds::CartesianIndices{N,R}) where {N,R<:NTuple{N, AbstractUnitRange}}`): covered in `multidimensional-index-traits-and-queries`.
- `linearIndices@615` (`function Base.LinearIndices(inds::CartesianIndices)`): covered in `multidimensional-index-traits-and-queries`.
- `collectCartesianUnit@631` (`function Base.collect(inds::CartesianIndices{N, R}) where {N,R<:NTuple{N, AbstractUnitRange}}`): covered in `multidimensional-index-traits-and-queries`.
- `collectCartesian@634` (`function Base.collect(inds::CartesianIndices)`): covered in `multidimensional-index-traits-and-queries`.
- `intersectCartesian@644` (`Base.intersect(a::CartesianIndices{N}, b::CartesianIndices{N}) where N =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `subsetCartesian@646` (`Base.issubset(a::CartesianIndices{N}, b::CartesianIndices{N}) where N =`): covered in `multidimensional-cartesian-indices-and-regions`.
- `partitionEltypeLinear@651` (`eltype(::Type{PartitionIterator{T}}) where {T<:ReshapedArrayLF} = SubArray{eltype(T), 1, T, Tuple{UnitRange{Int}}, true}`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionEltypeCartesian@652` (`eltype(::Type{PartitionIterator{T}}) where {T<:ReshapedArray} = SubArray{eltype(T), 1, T, Tuple{UnitRange{Int}}, false}`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionIteratorEltype@653` (`Iterators.IteratorEltype(::Type{<:PartitionIterator{T}}) where {T<:ReshapedArray} = Iterators.IteratorEltype(T)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionEltypeOneTo@655` (`eltype(::Type{PartitionIterator{T}}) where {T<:OneTo} = UnitRange{eltype(T)}`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionEltypeRange@656` (`eltype(::Type{PartitionIterator{T}}) where {T<:Union{UnitRange, StepRange, StepRangeLen, LinRange}} = T`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionRangeIteratorEltype@657` (`Iterators.IteratorEltype(::Type{<:PartitionIterator{T}}) where {T<:Union{OneTo, UnitRange, StepRange, StepRangeLen, LinRange}} = Iterators.IteratorEltype(T)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionIterateFirst@659` (`@inline function iterate(iter::CartesianPartition)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionIterateNext@664` (`@inline function iterate(iter::CartesianPartition, (state, n))`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionSimdOuter@670` (`@inline function simd_outer_range(iter::CartesianPartition)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionSplitdim1@677` (`function splitdim1(i, mi)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionSkipLength@688` (`@inline function skip_len_I(i::Int, I::CartesianIndex)`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionSimdOuter2@695` (`@inline function simd_outer_range(iter::CartesianPartition{CartesianIndex{2}})`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionSkipLength2@706` (`@inline function skip_len_I(I::CartesianIndex{1})`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionSimdInner@713` (`@inline simd_inner_length(iter::CartesianPartition, (_, len, _)::Tuple{Int,Int,CartesianIndex}) = len`): covered in `multidimensional-cartesian-iteration-and-split`.
- `partitionSimdIndex@714` (`@propagate_inbounds simd_index(iter::CartesianPartition, (skip, _, I)::Tuple{Int,Int,CartesianIndex}, n::Int) =`): covered in `multidimensional-cartesian-iteration-and-split`.
- `atomicMixed@735` (`function $fn($(args...), i::Union{Integer,CartesianIndex}...)`): covered in `multidimensional-logical-and-indexing`.
- `atomicCartesian@739` (`function $fn($(args...), i::CartesianIndex)`): covered in `multidimensional-logical-and-indexing`.
- `atomicIntegers@743` (`function $fn($(args...), i::Integer...)`): covered in `multidimensional-logical-and-indexing`.
- `checkboundsCartesian@757` (`@inline checkbounds(::Type{Bool}, A::AbstractArray, i::CartesianIndex) =`): covered in `multidimensional-logical-and-indexing`.
- `checkboundsIndicesCartesian@760` (`@inline function checkbounds_indices(::Type{Bool}, inds::Tuple, I::Tuple{CartesianIndex,Vararg})`): covered in `multidimensional-logical-and-indexing`.
- `checkindexCartesian@764` (`@inline checkindex(::Type{Bool}, inds::Tuple, I::CartesianIndex) =`): covered in `multidimensional-logical-and-indexing`.
- `checkindexCartesianRange@766` (`@inline checkindex(::Type{Bool}, inds::Tuple, i::AbstractRange{<:CartesianIndex}) =`): covered in `multidimensional-logical-and-indexing`.
- `arrayGetMixed@772` (`@propagate_inbounds getindex(A::Array, i1::Union{Integer, CartesianIndex}, I::Union{Integer, CartesianIndex}...) =`): covered in `multidimensional-logical-and-indexing`.
- `arraySetMixed@774` (`@propagate_inbounds setindex!(A::Array, v, i1::Union{Integer, CartesianIndex}, I::Union{Integer, CartesianIndex}...) =`): covered in `multidimensional-logical-and-indexing`.
- `checkboundsCartesianArray@779` (`@inline checkbounds(::Type{Bool}, A::AbstractArray, i::AbstractArray{CartesianIndex{N}}) where {N} =`): covered in `multidimensional-logical-and-indexing`.
- `checkboundsIndicesCartesianArray@782` (`@inline function checkbounds_indices(::Type{Bool}, inds::Tuple, I::Tuple{AbstractArray{CartesianIndex{N}},Vararg}) where N`): covered in `multidimensional-logical-and-indexing`.
- `checkindexCartesianIndices@786` (`@inline checkindex(::Type{Bool}, inds::Tuple, I::CartesianIndices) =`): covered in `multidimensional-logical-and-indexing`.
- `indexNdimsScalar@792` (`@inline index_ndims(i1, I...) = (true, index_ndims(I...)...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexNdimsCartesian@793` (`@inline function index_ndims(i1::CartesianIndex, I...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexNdimsCartesianArray@796` (`@inline function index_ndims(i1::AbstractArray{CartesianIndex{N}}, I...) where N`): covered in `multidimensional-index-traits-and-queries`.
- `indexNdimsEmpty@799` (`index_ndims() = ()`): covered in `multidimensional-index-traits-and-queries`.
- `indexDimsumScalar@803` (`@inline index_dimsum(i1, I...) = (index_dimsum(I...)...,)`): covered in `multidimensional-index-traits-and-queries`.
- `indexDimsumColon@804` (`@inline index_dimsum(::Colon, I...) = (true, index_dimsum(I...)...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexDimsumMask@805` (`@inline index_dimsum(::AbstractArray{Bool}, I...) = (true, index_dimsum(I...)...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexDimsumArray@806` (`@inline function index_dimsum(::AbstractArray{<:Any,N}, I...) where N`): covered in `multidimensional-index-traits-and-queries`.
- `indexDimsumEmpty@809` (`index_dimsum() = ()`): covered in `multidimensional-index-traits-and-queries`.
- `indexLengthsEmpty@812` (`index_lengths() = ()`): covered in `multidimensional-index-traits-and-queries`.
- `indexLengthsScalar@813` (`@inline index_lengths(::Real, rest...) = (1, index_lengths(rest...)...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexLengthsArray@814` (`@inline index_lengths(A::AbstractArray, rest...) = (length(A), index_lengths(rest...)...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexShapeEmpty@818` (`index_shape() = ()`): covered in `multidimensional-index-traits-and-queries`.
- `indexShapeScalar@819` (`@inline index_shape(::Real, rest...) = index_shape(rest...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexShapeArray@820` (`@inline index_shape(A::AbstractArray, rest...) = (axes(A)..., index_shape(rest...)...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexSizesEmpty@822` (`index_sizes() = ()`): covered in `multidimensional-index-traits-and-queries`.
- `indexSizesScalar@823` (`@inline index_sizes(::Real, rest...) = index_sizes(rest...)`): covered in `multidimensional-index-traits-and-queries`.
- `indexSizesArray@824` (`@inline index_sizes(A::AbstractArray, rest...) = (size(A)..., index_sizes(rest...)...)`): covered in `multidimensional-index-traits-and-queries`.
- `logicalInner@837` (`LogicalIndex{T,A}(mask::A) where {T,A<:AbstractArray{Bool}} = new(mask, count(mask))`): covered in `multidimensional-logical-and-indexing`.
- `logicalVector@839` (`LogicalIndex(mask::AbstractVector{Bool}) = LogicalIndex{Int, typeof(mask)}(mask)`): covered in `multidimensional-logical-and-indexing`.
- `logicalArray@840` (`LogicalIndex(mask::AbstractArray{Bool, N}) where {N} = LogicalIndex{CartesianIndex{N}, typeof(mask)}(mask)`): covered in `multidimensional-logical-and-indexing`.
- `logicalExplicitInt@841` (`LogicalIndex{Int}(mask::AbstractArray) = LogicalIndex{Int, typeof(mask)}(mask)`): covered in `multidimensional-logical-and-indexing`.
- `logicalSize@842` (`size(L::LogicalIndex) = (L.sum,)`): covered in `multidimensional-logical-and-indexing`.
- `logicalCollect@843` (`collect(L::LogicalIndex) = [i for i in L]`): covered in `multidimensional-logical-and-indexing`.
- `logicalShow@844` (`show(io::IO, r::LogicalIndex) = print(io,collect(r))`): covered in `multidimensional-logical-and-indexing`.
- `logicalPrintArray@845` (`print_array(io::IO, X::LogicalIndex) = print_array(io, collect(X))`): covered in `multidimensional-logical-and-indexing`.
- `logicalIterateIntFirst@851` (`@inline function iterate(L::LogicalIndex{Int})`): covered in `multidimensional-logical-and-indexing`.
- `logicalIterateCartesianFirst@855` (`@inline function iterate(L::LogicalIndex{<:CartesianIndex})`): covered in `multidimensional-logical-and-indexing`.
- `logicalIterate@859` (`@propagate_inbounds function iterate(L::LogicalIndex, s)`): covered in `multidimcov-multidimensional-repair-c2, multidimcov-logicalindex-mutable-mask`.
- `logicalBitIntFirst@874` (`@inline function iterate(L::LogicalIndex{Int,<:BitArray})`): covered in `multidimensional-logical-and-indexing`.
- `logicalBitCartesianFirst@879` (`@inline function iterate(L::LogicalIndex{<:CartesianIndex,<:BitArray})`): covered in `multidimensional-logical-and-indexing`.
- `logicalBitIterate@885` (`@inline function iterate(L::LogicalIndex{<:Any,<:BitArray}, (i1, Bi, irest, c))`): covered in `multidimensional-logical-and-indexing`.
- `checkboundsLogical@900` (`checkbounds(::Type{Bool}, A::AbstractArray, i::LogicalIndex) = checkbounds(Bool, A, i.mask)`): covered in `multidimensional-logical-and-indexing`.
- `checkindexLogicalAxis@902` (`checkindex(::Type{Bool}, inds::AbstractUnitRange, i::LogicalIndex) = checkindex(Bool, inds, i.mask)`): covered in `multidimensional-logical-and-indexing`.
- `checkindexLogicalTuple@903` (`checkindex(::Type{Bool}, inds::Tuple, i::LogicalIndex) = checkindex(Bool, inds, i.mask)`): covered in `multidimensional-logical-and-indexing`.
- `checkboundsMask@907` (`checkbounds(::Type{Bool}, A::AbstractArray, i::AbstractArray{Bool}) =`): covered in `multidimensional-logical-and-indexing`.
- `checkboundsVectorMask@910` (`checkbounds(::Type{Bool}, A::AbstractArray, i::AbstractVector{Bool}) =`): covered in `multidimensional-logical-and-indexing`.
- `checkboundsIndicesMask@912` (`@inline function checkbounds_indices(::Type{Bool}, inds::Tuple, I::Tuple{AbstractArray{Bool},Vararg})`): covered in `multidimensional-logical-and-indexing`.
- `checkindexVectorMask@916` (`checkindex(::Type{Bool}, inds::AbstractUnitRange, I::AbstractVector{Bool}) = axes1(I) == inds`): covered in `multidimensional-logical-and-indexing`.
- `checkindexRangeMask@917` (`checkindex(::Type{Bool}, inds::AbstractUnitRange, I::AbstractRange{Bool}) = axes1(I) == inds`): covered in `multidimensional-logical-and-indexing`.
- `checkindexMaskTuple@918` (`checkindex(::Type{Bool}, inds::Tuple, I::AbstractArray{Bool}) = _check_boolean_axes(inds, axes(I))`): covered in `multidimensional-logical-and-indexing`.
- `checkBooleanAxesCons@919` (`_check_boolean_axes(inds::Tuple, axes::Tuple) = (inds[1] == axes[1]) && _check_boolean_axes(tail(inds), tail(axes))`): covered in `multidimensional-index-traits-and-queries`.
- `checkBooleanAxesEmpty@920` (`_check_boolean_axes(::Tuple{}, axes::Tuple) = all(==(OneTo(1)), axes)`): covered in `multidimensional-index-traits-and-queries`.
- `ensureIndexableEmpty@922` (`ensure_indexable(I::Tuple{}) = ()`): covered in `multidimensional-logical-and-indexing`.
- `ensureIndexableCons@923` (`@inline ensure_indexable(I::Tuple{Any, Vararg{Any}}) = (I[1], ensure_indexable(tail(I))...)`): covered in `multidimensional-logical-and-indexing`.
- `ensureIndexableLogical@924` (`@inline ensure_indexable(I::Tuple{LogicalIndex, Vararg{Any}}) = (collect(I[1]), ensure_indexable(tail(I))...)`): covered in `multidimensional-logical-and-indexing`.
- `toIndicesMixed@928` (`@inline to_indices(A, I::Tuple{Vararg{Union{Integer, CartesianIndex}}}) = to_indices(A, (), I)`): covered in `multidimensional-logical-and-indexing`.
- `dropZeroDim@929` (`_drop_zerodim(I::Tuple{CartesianIndex{0}, Vararg}) = (@inline; _drop_zerodim(tail(I)))`): covered in `multidimensional-logical-and-indexing`.
- `toIndicesCartesian@932` (`@inline function to_indices(A, inds, I::Tuple{CartesianIndex{N}, Vararg}) where N`): covered in `multidimensional-logical-and-indexing`.
- `toIndicesCartesianArray@937` (`@inline function to_indices(A, inds, I::Tuple{AbstractArray{CartesianIndex{N}}, Vararg}) where N`): covered in `multidimensional-logical-and-indexing`.
- `toIndicesMask@942` (`@inline function to_indices(A, inds, I::Tuple{AbstractArray{Bool, N}, Vararg}) where N`): covered in `multidimensional-logical-and-indexing`.
- `toIndicesSingleMask@947` (`@inline to_indices(A, I::Tuple{AbstractArray{Bool}}) = (_maybe_linear_logical_index(IndexStyle(A), A, I[1]),)`): covered in `multidimensional-logical-and-indexing`.
- `maybeLinearLogicalDefault@948` (`_maybe_linear_logical_index(::IndexStyle, A, i) = to_index(A, i)`): covered in `multidimensional-logical-and-indexing`.
- `maybeLinearLogicalLinear@949` (`_maybe_linear_logical_index(::IndexLinear, A, i) = LogicalIndex{Int}(i)`): covered in `multidimensional-logical-and-indexing`.
- `toIndicesColon@952` (`@inline to_indices(A, inds, I::Tuple{Colon, Vararg}) =`): covered in `multidimensional-logical-and-indexing`.
- `uncolonEmpty@955` (`uncolon(::Tuple{}) = Slice(OneTo(1))`): covered in `multidimensional-logical-and-indexing`.
- `uncolonCons@956` (`uncolon(inds::Tuple) = Slice(inds[1])`): covered in `multidimensional-logical-and-indexing`.
- `precheckedFirst@964` (`@propagate_inbounds _prechecked_iterate(iter) = iterate(iter)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedNext@965` (`@propagate_inbounds _prechecked_iterate(iter, state) = iterate(iter, state)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedUnitFirst@967` (`_prechecked_iterate(iter::AbstractUnitRange) = first(iter), first(iter)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedUnitNext@968` (`function _prechecked_iterate(iter::AbstractUnitRange, i)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedLinearFirst@972` (`_prechecked_iterate(iter::LinearIndices) = first(iter), first(iter)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedLinearNext@973` (`function _prechecked_iterate(iter::LinearIndices, i)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedCartesianFirst@977` (`_prechecked_iterate(iter::CartesianIndices) = first(iter), first(iter)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedCartesianNext@978` (`function _prechecked_iterate(iter::CartesianIndices, i::CartesianIndex)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedSpecialFirst@982` (`_prechecked_iterate(iter::SCartesianIndices2) = first(iter), first(iter)`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `precheckedSpecialNext@983` (`function _prechecked_iterate(iter::SCartesianIndices2{K}, (;i, j)) where {K}`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `getindexScalarZero@989` (`getindex(x::Union{Number,AbstractChar}, ::CartesianIndex{0}) = x`): covered in `multidimensional-logical-and-indexing`.
- `getindexTupleCartesian@990` (`getindex(t::Tuple,  i::CartesianIndex{1}) = getindex(t, i.I[1])`): covered in `multidimensional-logical-and-indexing`.
- `getindexAbstract@995` (`@inline function _getindex(l::IndexStyle, A::AbstractArray, I::Union{Real, AbstractArray}...)`): covered in `multidimensional-logical-and-indexing`.
- `maybeReshapeLinear@1000` (`_maybe_reshape(::IndexLinear, A::AbstractArray, I...) = A`): covered in `multidimensional-logical-and-indexing`.
- `maybeReshapeVector@1001` (`_maybe_reshape(::IndexCartesian, A::AbstractVector, I...) = A`): covered in `multidimensional-logical-and-indexing`.
- `maybeReshapeCartesian@1002` (`@inline _maybe_reshape(::IndexCartesian, A::AbstractArray, I...) = __maybe_reshape(A, index_ndims(I...))`): covered in `multidimensional-logical-and-indexing`.
- `reshapeMatchingRank@1003` (`@inline __maybe_reshape(A::AbstractArray{T,N}, ::NTuple{N,Any}) where {T,N} = A`): covered in `multidimensional-logical-and-indexing`.
- `reshapeDifferentRank@1004` (`@inline __maybe_reshape(A::AbstractArray, ::NTuple{N,Any}) where {N} = reshape(A, Val(N))`): covered in `multidimensional-logical-and-indexing`.
- `unsafeGetindex@1006` (`function _unsafe_getindex(::IndexStyle, A::AbstractArray, I::Vararg{Union{Real, AbstractArray}, N}) where N`): covered in `multidimensional-logical-and-indexing`.
- `generateUnsafeGetindexBody@1015` (`function _generate_unsafe_getindex!_body(N::Int)`): covered in `multidimcov-multidimensional-repair-d1`.
- `unsafeGetindexBang@1030` (`@generated function _unsafe_getindex!(dest::AbstractArray, src::AbstractArray, I::Vararg{Union{Real, AbstractArray}, N}) where N`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `unsafeGetindexBangOne@1035` (`@eval function _unsafe_getindex!(dest::AbstractArray, src::AbstractArray, I::Vararg{Union{Real, AbstractArray},1})`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `unsafeGetindexBangTwo@1039` (`@eval function _unsafe_getindex!(dest::AbstractArray, src::AbstractArray, I::Vararg{Union{Real, AbstractArray},2})`): covered in `multidimcov-multidimensional-repair-d1, multidimensional-logical-and-indexing`.
- `throwChecksizeError@1043` (`@noinline throw_checksize_error(A, sz) = throw(DimensionMismatch("output array is the wrong size; expected $sz, got $(size(A))"))`): covered in `multidimensional-logical-and-indexing`.
- `setindexAbstract@1046` (`function _setindex!(l::IndexStyle, A::AbstractArray, x, I::Union{Real, AbstractArray}...)`): covered in `multidimensional-logical-and-indexing`.
- `generateUnsafeSetindexBody@1053` (`function _generate_unsafe_setindex!_body(N::Int)`): covered in `multidimensional-logical-and-indexing`.
- `unsafeSetindexBang@1069` (`@generated function _unsafe_setindex!(::IndexStyle, A::AbstractArray, x, I::Vararg{Union{Real,AbstractArray}, N}) where N`): covered in `multidimensional-logical-and-indexing`.
- `unsafeSetindexBangOne@1073` (`@eval function _unsafe_setindex!(::IndexStyle, A::AbstractArray, x, I::Vararg{Union{Real,AbstractArray},1})`): covered in `multidimensional-logical-and-indexing`.
- `unsafeSetindexBangTwo@1077` (`@eval function _unsafe_setindex!(::IndexStyle, A::AbstractArray, x, I::Vararg{Union{Real,AbstractArray},2})`): covered in `multidimensional-logical-and-indexing`.
- `diffVector@1081` (`diff(a::AbstractVector) = diff(a, dims=1)`): covered in `arrayops-diff`.
- `diffArray@1113` (`function diff(a::AbstractArray{T,N}; dims::Integer) where {T,N}`): covered in `arrayops-diff, multidim-diff-size`.
- `diffRange@1123` (`function diff(r::AbstractRange{T}; dims::Integer=1) where {T}`): covered in `arrayops-diff`.
- `mightaliasSubarray@1130` (`function mightalias(A::SubArray, B::SubArray)`): covered in `broadcastviews-overlap-conservative, broadcastviews-cartesian-alias`.
- `parentsMatchAbstract@1153` (`_parentsmatch(A::AbstractArray, B::AbstractArray) = A === B`): covered in `broadcastviews-overlap-conservative`.
- `parentsMatchDense@1154` (`_parentsmatch(A::DenseArray, B::DenseArray) = elsize(A) == elsize(B) && pointer(A) == pointer(B) && size(A) == size(B)`): covered in `broadcastviews-overlap-conservative`.
- `parentsMatchStrided@1155` (`_parentsmatch(A::StridedArray, B::StridedArray) = elsize(A) == elsize(B) && pointer(A) == pointer(B) && strides(A) == strides(B)`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapEmpty@1158` (`_indicesmightoverlap(A::Tuple{}, B::Tuple{}) = true`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapLeftEmpty@1159` (`_indicesmightoverlap(A::Tuple{}, B::Tuple) = error("malformed subarray")`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapRightEmpty@1160` (`_indicesmightoverlap(A::Tuple, B::Tuple{}) = error("malformed subarray")`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapRanges@1162` (`@inline function _indicesmightoverlap(A::Tuple{AbstractRange, Vararg{Any}}, B::Tuple{AbstractRange, Vararg{Any}})`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapUnitRanges@1166` (`@inline function _indicesmightoverlap(A::Tuple{AbstractUnitRange, Vararg{Any}}, B::Tuple{AbstractUnitRange, Vararg{Any}})`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapScalars@1170` (`@inline _indicesmightoverlap(A::Tuple{Real, Vararg{Any}}, B::Tuple{Real, Vararg{Any}}) =`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapScalarArray@1172` (`@inline _indicesmightoverlap(A::Tuple{Real, Vararg{Any}}, B::Tuple{AbstractArray, Vararg{Any}}) =`): covered in `broadcastviews-overlap-conservative, broadcastviews-cartesian-alias`.
- `indicesOverlapArrayScalar@1174` (`@inline _indicesmightoverlap(A::Tuple{AbstractArray, Vararg{Any}}, B::Tuple{Real, Vararg{Any}}) =`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapArrays@1177` (`@inline function _indicesmightoverlap(A::Tuple{AbstractArray, Vararg{Any}}, B::Tuple{AbstractArray, Vararg{Any}})`): covered in `broadcastviews-overlap-conservative`.
- `indicesOverlapFallback@1188` (`_indicesmightoverlap(A::Tuple{Any, Vararg{Any}}, B::Tuple{Any, Vararg{Any}}) = true`): covered in `broadcastviews-overlap-conservative`.
- `copytoCartesian@1190` (`function copyto!(dest::AbstractArray{T1,N}, Rdest::CartesianIndices{N},`): covered in `multidim-copyto-empty-size, multidim-circshift-formula, multidim-circcopy-nonempty`.
- `circshiftEmpty@1246` (`circshift!(dest::AbstractArray, src, ::Tuple{}) = copyto!(dest, src)`): covered in `multidim-circshift-formula`.
- `circshift@1257` (`@noinline function circshift!(dest::AbstractArray{T,N}, src, shiftamt::DimsInteger) where {T,N}`): covered in `multidim-circshift-formula`.
- `circshiftConvert@1265` (`circshift!(dest::AbstractArray, src, shiftamt) =`): covered in `multidim-circshift-formula`.
- `circshiftCons@1284` (`@inline function _circshift!(dest, rdest, src, rsrc,`): covered in `multidim-circshift-formula`.
- `circshiftBase@1297` (`function _circshift!(dest, rdest, src, rsrc, inds, shiftamt)`): covered in `multidim-circshift-formula`.
- `circcopy@1337` (`function circcopy!(dest, src)`): covered in `multidim-circcopy-empty, multidim-circcopy-nonempty`.
- `circcopyCons@1349` (`@inline function _circcopy!(dest, rdest, indsdest::Tuple{AbstractUnitRange,Vararg{Any}},`): covered in `multidim-circcopy-empty, multidim-circcopy-nonempty`.
- `circcopyBase@1364` (`function _circcopy!(dest, rdest, indsdest, src, rsrc, indssrc)`): covered in `multidim-circcopy-empty, multidim-circcopy-nonempty`.
- `bitGetindexContiguous@1374` (`@inline function _unsafe_getindex!(X::BitArray, B::BitArray, I0::Union{AbstractUnitRange{Int},Slice})`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitGetindexRanges@1380` (`@generated function _unsafe_getindex!(X::BitArray, B::BitArray,`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitGetindexGeneral@1419` (`@generated function _unsafe_getindex!(X::BitArray, B::BitArray, I::Union{Int,AbstractArray{Int}}...)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `copyToBitarrayChunks@1438` (`function copy_to_bitarray_chunks!(Bc::Vector{UInt64}, pos_d::Int, C::StridedArray, pos_s::Int, numbits::Int)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `tryBoolConversion@1455` (`@inline try_bool_conversion(x::Real) =`): covered in `multidimensional-bitarray-and-slice-ops`.
- `uncheckedBoolConvert@1457` (`@inline unchecked_bool_convert(x::Real) = x == 1`): covered in `multidimensional-bitarray-and-slice-ops`.
- `copyToBitarrayChunksReal@1459` (`function copy_to_bitarray_chunks!(Bc::Vector{UInt64}, pos_d::Int, C::StridedArray{<:Real}, pos_s::Int, numbits::Int)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitSetindexContiguous@1516` (`@inline function setindex!(B::BitArray, X::Union{StridedArray,BitArray}, J0::D) where {D<:Union{Colon,AbstractUnitRange{Int}}}`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitSetindexRanges@1527` (`@inline function setindex!(B::BitArray, X::Union{StridedArray,BitArray},`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitUnsafeSetindexRanges@1533` (`@generated function _unsafe_setindex!(B::BitArray, X::Union{StridedArray,BitArray},`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitSetindexAbstract@1568` (`@propagate_inbounds function setindex!(B::BitArray, X::AbstractArray,`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitFillContiguous@1574` (`function fill!(V::SubArray{Bool, <:Any, <:BitArray, <:Tuple{AbstractUnitRange{Int}}}, x)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitFillRanges@1583` (`fill!(V::SubArray{Bool, <:Any, <:BitArray, <:Tuple{AbstractUnitRange{Int}, Vararg{Union{Int,AbstractUnitRange{Int}}}}}, x) =`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitUnsafeFillIndices@1586` (`@generated function _unsafe_fill_indices!(B::BitArray, x,`): covered in `multidimensional-bitarray-and-slice-ops`.
- `bitIsassigned@1621` (`@generated function isassigned(B::BitArray, I_0::Int, I::Int...)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `isassignedCartesian@1637` (`@propagate_inbounds isassigned(A::AbstractArray, i::CartesianIndex) = isassigned(A, Tuple(i)...)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `isassignedMixed@1638` (`@propagate_inbounds function isassigned(A::AbstractArray, i::Union{Integer, CartesianIndex}...)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `isassignedIntegers@1641` (`@inline function isassigned(A::AbstractArray, i::Integer...)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `permutedims@1669` (`function permutedims(B::StridedArray, perm)`): covered in `multidimcov-permutedims-offset-view`.
- `checkdimsPermArrays@1678` (`checkdims_perm(P::AbstractArray{TP,N}, B::AbstractArray{TB,N}, perm) where {TP,TB,N} = checkdims_perm(axes(P), axes(B), perm)`): covered in `multidimcov-permutedims-offset-view, multidimensional-bitarray-and-slice-ops`.
- `checkdimsPerm@1679` (`function checkdims_perm(indsP::NTuple{N, AbstractUnitRange}, indsB::NTuple{N, AbstractUnitRange}, perm) where {N}`): covered in `multidimcov-permutedims-offset-view`.
- `permutedimsBang@1689` (`@eval @generated function permutedims!(P::$PT{$(V...)}, B::$BT{$(V...)}, perm) where $(V...)`): covered in `multidimcov-permutedims-offset-view`.
- `prehashedHash@1723` (`hash(x::Prehashed) = x.hash`): covered in `ranges-hash-short-equal-consistency`.
- `unique@1764` (`unique(A::AbstractArray; dims::D = :) where {D<:Union{Colon,Integer}} = _unique_dims(A, dims)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `uniqueDimsColon@1766` (`_unique_dims(A::AbstractArray, dims::Colon) = invoke(unique, Tuple{Any}, A)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `uniqueDims@1768` (`@generated function _unique_dims(A::AbstractArray{T,N}, dim::Integer) where {T,N}`): covered in `multidimensional-bitarray-and-slice-ops`.
- `showargPairsInteger@1839` (`function Base.showarg(io::IO, r::Iterators.Pairs{<:Integer, <:Any, <:Any, T}, toplevel) where T <: Union{AbstractVector, Tuple}`): covered in `multidimensional-bitarray-and-slice-ops`.
- `showargPairsCartesian@1842` (`function Base.showarg(io::IO, r::Iterators.Pairs{<:CartesianIndex, <:Any, <:Any, T}, toplevel) where T <: AbstractArray`): covered in `multidimensional-bitarray-and-slice-ops`.
- `showargPairsVector@1846` (`function Base.showarg(io::IO, r::Iterators.Pairs{<:CartesianIndex, <:Any, <:Any, T}, toplevel) where T<:AbstractVector`): covered in `multidimensional-bitarray-and-slice-ops`.
- `sortslices@1969` (`function sortslices(A::AbstractArray; dims::Union{Integer, Tuple{Vararg{Integer}}}, kws...)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `sortslicesBang@1981` (`function _sortslices!(B, A, ::Val{dims}; kws...) where dims`): covered in `multidimensional-bitarray-and-slice-ops`.
- `refGetindexZero@1992` (`getindex(b::Ref, ::CartesianIndex{0}) = getindex(b)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `refSetindexZero@1993` (`setindex!(b::Ref, x, ::CartesianIndex{0}) = setindex!(b, x)`): covered in `multidimensional-bitarray-and-slice-ops`.
- `hashFib@1997` (`function _hash_fib(A, h::UInt)`): covered in `ranges-hash-short-equal-consistency`.
- `unionSplitCons@2077` (`@inline function union_split(f, @nospecialize(x), ts::Tuple{Val{T}, Vararg{Val,N}}, args...) where {T, N}`): covered in `ranges-hash-short-equal-consistency`.
- `unionSplitEmpty@2084` (`@inline union_split(f, x, ::Tuple{}, args::Vararg{Any, N}) where {N} = f(x, args...)`): covered in `ranges-hash-short-equal-consistency`.
- `hashShaped@2086` (`function hash_shaped(A, h0::UInt, eltype_hint=())`): covered in `ranges-hash-short-equal-consistency`.
- `hashArray@2123` (`hash(A::AbstractArray, h::UInt) = hash_shaped(A, h ⊻ hash_abstractarray_seed)`): covered in `ranges-hash-short-equal-consistency`.
-/

/-- Foreign interfaces used by the array hashing methods. The Fibonacci branch
is instantiated with its source definition, including all of its foreign callees. -/
structure ShortHashCalls (A : Type) where
  Value : Type
  Axis : Type
  AxisValue : Type
  Length : Type
  FirstIndex : Type
  Offset : Type
  IndexN : Type
  IndexNI : Type
  Index : Type
  Limit : Type
  Key : Type
  KeySet : Type
  LinearMap : Type
  Tag : Type
  iterator : ForIn Result A Value
  axes : A → List Axis
  first : Axis → AxisValue
  last : Axis → AxisValue
  hashAxes : List AxisValue → JInt .u64 → Result (JInt .u64)
  length : A → Length
  lessLength : Length → I64 → Bool
  subtractLength : Length → I64 → Result Limit
  firstindex : A → FirstIndex
  subtractFirst : FirstIndex → I64 → Result Offset
  addN : Offset → I64 → Result IndexN
  addI : IndexN → I64 → Result IndexNI
  subtractOne : IndexNI → I64 → Result Index
  getindex : A → Index → Result Value
  getindexRemainder : A → IndexN → Result Value
  isa : Value → Tag → Bool
  hashValue : Value → JInt .u64 → Result (JInt .u64)
  leLimit : I64 → Limit → Bool
  leLength : I64 → Length → Bool
  hashMix : JInt .u64 → JInt .u64 → JInt .u64
  hashUInt : JInt .u64 → JInt .u64
  keys : A → Result KeySet
  linearIndices : KeySet → Result LinearMap
  vec : KeySet → Result KeySet
  lastKey : KeySet → Result Key
  keyToLinear : LinearMap → Key → Result I64
  linearToKey : KeySet → I64 → Result Key
  oneunit : I64 → I64
  firstLinear : KeySet → Result I64
  getindexFib : A → Key → Result Value
  mod1 : I64 → I64 → Result I64
  rem : I64 → I64 → Result I64
  hashKey : Key → JInt .u64 → Result (JInt .u64)
  findprevDistinct : Value → A → Key → Result (Option Key)

private theorem unionSplitHashDispatch_eq {V Tag : Type} (isa : V → Tag → Bool)
    (hash : V → JInt .u64 → Result (JInt .u64)) (value : V) :
    ∀ (hint : List Tag) (seed : JInt .u64),
      unionSplitHashDispatch isa hash value hint seed = hash value seed
  | [], _ => rfl
  | tag :: rest, seed => by
    unfold unionSplitHashDispatch unionSplitCons
    cases isa value tag
    · exact unionSplitHashDispatch_eq isa hash value rest seed
    · rfl

private theorem forIn_integer_values {V : Type} (value : V → Int)
    (hash : Int → JInt .u64 → JInt .u64) (xs : List V) (seed : JInt .u64) :
    (forIn xs seed (fun x h => .ok (.yield (hash (value x) h))) : Result (JInt .u64)) =
      .ok ((xs.map value).foldl (fun h x => hash x h) seed) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, bind, Except.bind, List.map_cons, List.foldl_cons]
    exact ih _


/-- Equal integer-valued arrays with equal axes and contents have equal hashes
across the direct short branch (for any `union_split` type-hint list), the
8-stream unrolled + remainder branch, and the `_hash_fib` Fibonacci sampling
and collision loop; and `hash(x::Prehashed)` returns `x.hash`. -/
def ShortEqualArrayHashConsistency : Prop :=
  ∀ (A : Type) (c : ShortHashCalls A) (contents : A → List c.Value)
    (axisValue : c.AxisValue → Int) (elementValue : c.Value → Int)
    (integerHash : Int → JInt .u64 → JInt .u64)
    (tupleHash : List Int → JInt .u64 → JInt .u64),
    (∀ (a : A) (S : Type) (initial : S)
      (step : c.Value → S → Result (ForInStep S)),
      c.iterator.forIn a initial step = forIn (contents a) initial step) →
    (∀ values seed, c.hashAxes values seed = .ok (tupleHash (values.map axisValue) seed)) →
    (∀ value seed, c.hashValue value seed = .ok (integerHash (elementValue value) seed)) →
    ∀ (a b : A) (seed : JInt .u64) (hint : List c.Tag),
      ((c.axes a).map c.first).map axisValue = ((c.axes b).map c.first).map axisValue →
      ((c.axes a).map c.last).map axisValue = ((c.axes b).map c.last).map axisValue →
      (contents a).map elementValue = (contents b).map elementValue →
      let fibHash := hashFib c.keys c.linearIndices c.vec c.lastKey c.keyToLinear c.linearToKey
        c.oneunit c.firstLinear c.getindexFib c.mod1 c.rem c.hashKey c.hashValue
        c.hashMix c.hashUInt c.findprevDistinct
      let actualHash := fun arr s hnt => hashArray (fun x h =>
        @hashShaped A c.Value (List c.Tag) c.Axis c.AxisValue c.Length c.FirstIndex
          c.Offset c.IndexN c.IndexNI c.Index c.Limit c.iterator
          c.axes c.first c.last c.hashAxes c.length c.lessLength c.subtractLength
          c.firstindex c.subtractFirst c.addN c.addI c.subtractOne
          c.getindex c.getindexRemainder (unionSplitHashDispatch c.isa c.hashValue)
          c.leLimit c.leLength c.hashMix c.hashUInt
          fibHash x h hnt) arr s
      (∀ h : JInt .u64, prehashedHash h = h) ∧
      (∀ v s, unionSplitHashDispatch c.isa c.hashValue v hint s =
        .ok (integerHash (elementValue v) s)) ∧
      (c.lessLength (c.length a) (int 8) = true →
       c.lessLength (c.length b) (int 8) = true →
        ∃ result, actualHash a seed hint = some (.ok result) ∧
          actualHash b seed hint = some (.ok result)) ∧
      (c.length a = c.length b →
       c.firstindex a = c.firstindex b →
       (∀ idx, c.getindex a idx = c.getindex b idx) →
       (∀ idx, c.getindexRemainder a idx = c.getindexRemainder b idx) →
       c.keys a = c.keys b →
       (∀ k, c.getindexFib a k = c.getindexFib b k) →
       (∀ v k, c.findprevDistinct v a k = c.findprevDistinct v b k) →
        fibHash a seed = fibHash b seed ∧
        actualHash a seed hint = actualHash b seed hint)

theorem shortEqualArrayHashConsistency : ShortEqualArrayHashConsistency := by
  intro A c contents axisValue elementValue integerHash tupleHash iteration axesHash valueHash
    a b seed hint firstEqual lastEqual elementsEqual
  dsimp only
  let initial := JInt.wrap .u64 (Int.ofNat (Nat.xor seed.val.toNat 0x7e2d6fb6448beb77))
  let shape := tupleHash (((c.axes a).map c.last).map axisValue)
    (tupleHash (((c.axes a).map c.first).map axisValue) initial)
  let result := ((contents a).map elementValue).foldl (fun h x => integerHash x h) shape
  refine ⟨fun _ => rfl, fun v s => by rw [unionSplitHashDispatch_eq, valueHash],
    fun smallA smallB => ⟨result, ?_, ?_⟩,
    fun hlen hfirst hget hrem hkeys hgetFib hfind => ?_⟩
  · simp [hashArray, hashShaped, hashShaped.shapePrefix, hashShaped.shortChain,
      axesHash, smallA, unionSplitHashDispatch_eq, iteration, valueHash, forIn_integer_values,
      initial, shape, result, pure, Except.pure, bind, Except.bind]
  · simp [hashArray, hashShaped, hashShaped.shapePrefix, hashShaped.shortChain,
      axesHash, smallB, unionSplitHashDispatch_eq, iteration, ← firstEqual, ← lastEqual,
      valueHash, forIn_integer_values, ← elementsEqual,
      initial, shape, result, pure, Except.pure, bind, Except.bind]
  · have hfib_eq : ∀ h : JInt .u64,
        hashFib c.keys c.linearIndices c.vec c.lastKey c.keyToLinear c.linearToKey
          c.oneunit c.firstLinear c.getindexFib c.mod1 c.rem c.hashKey c.hashValue
          c.hashMix c.hashUInt c.findprevDistinct a h =
        hashFib c.keys c.linearIndices c.vec c.lastKey c.keyToLinear c.linearToKey
          c.oneunit c.firstLinear c.getindexFib c.mod1 c.rem c.hashKey c.hashValue
          c.hashMix c.hashUInt c.findprevDistinct b h := by
      intro h
      have hinit : hashFib.initialState c.keys c.linearIndices c.vec c.lastKey c.keyToLinear
          c.oneunit c.firstLinear a h =
          hashFib.initialState c.keys c.linearIndices c.vec c.lastKey c.keyToLinear
          c.oneunit c.firstLinear b h := by
        unfold hashFib.initialState; rw [hkeys]
      have hstep : ∀ ks map first,
          hashFib.step c.keyToLinear c.linearToKey c.getindexFib c.mod1 c.rem c.hashKey c.hashValue
            c.hashMix c.hashUInt c.findprevDistinct a h ks map first =
          hashFib.step c.keyToLinear c.linearToKey c.getindexFib c.mod1 c.rem c.hashKey c.hashValue
            c.hashMix c.hashUInt c.findprevDistinct b h ks map first := by
        intro ks map first
        funext state
        unfold hashFib.step
        simp only [hgetFib, hfind]
      unfold hashFib
      rw [hinit]
      cases hashFib.initialState c.keys c.linearIndices c.vec c.lastKey c.keyToLinear c.oneunit c.firstLinear b h with
      | error _ => rfl
      | ok val =>
        rcases val with ⟨ks, map, first, st⟩
        dsimp only
        rw [hstep ks map first]
    refine ⟨hfib_eq seed, ?_⟩
    unfold hashArray hashShaped
    have hpref : hashShaped.shapePrefix c.axes c.first c.last c.hashAxes c.length a initial =
        hashShaped.shapePrefix c.axes c.first c.last c.hashAxes c.length b initial := by
      unfold hashShaped.shapePrefix
      simp [axesHash, firstEqual, lastEqual, hlen, bind, Except.bind, pure, Except.pure]
    have hshort : ∀ h,
        @hashShaped.shortChain A c.Value (List c.Tag) c.iterator
          (unionSplitHashDispatch c.isa c.hashValue) a hint h =
        @hashShaped.shortChain A c.Value (List c.Tag) c.iterator
          (unionSplitHashDispatch c.isa c.hashValue) b hint h := by
      intro h
      simp [hashShaped.shortChain, unionSplitHashDispatch_eq, iteration, valueHash,
        forIn_integer_values, elementsEqual, bind, Except.bind, pure, Except.pure]
    have hspref : ∀ len,
        hashShaped.streamPrefix c.subtractLength c.firstindex c.subtractFirst a len =
        hashShaped.streamPrefix c.subtractLength c.firstindex c.subtractFirst b len := by
      intro len; unfold hashShaped.streamPrefix; rw [hfirst]
    have hsstep : ∀ off limit,
        hashShaped.streamStep c.addN c.addI c.subtractOne c.getindex
          (unionSplitHashDispatch c.isa c.hashValue) c.leLimit a hint off limit =
        hashShaped.streamStep c.addN c.addI c.subtractOne c.getindex
          (unionSplitHashDispatch c.isa c.hashValue) c.leLimit b hint off limit := by
      intro off limit; funext st; unfold hashShaped.streamStep; simp only [hget]
    have hrstep : ∀ off len,
        hashShaped.remainderStep c.addN c.getindexRemainder
          (unionSplitHashDispatch c.isa c.hashValue) c.leLength a hint off len =
        hashShaped.remainderStep c.addN c.getindexRemainder
          (unionSplitHashDispatch c.isa c.hashValue) c.leLength b hint off len := by
      intro off len; funext st; unfold hashShaped.remainderStep; simp only [hrem]
    dsimp only [initial] at hpref ⊢
    rw [hpref]
    cases hashShaped.shapePrefix c.axes c.first c.last c.hashAxes c.length b initial with
    | error _ => rfl
    | ok val =>
      rcases val with ⟨h, len⟩
      dsimp only
      by_cases h8 : c.lessLength len (int 8) = true
      · rw [ite_eq_left h8, ite_eq_left h8, hshort h]
      · rw [ite_eq_right h8, ite_eq_right h8]
        by_cases h32 : c.lessLength len (int 32768) = true
        · rw [ite_eq_left h32, ite_eq_left h32, hspref len]
          cases hashShaped.streamPrefix c.subtractLength c.firstindex c.subtractFirst b len with
          | error _ => rfl
          | ok pval =>
            rcases pval with ⟨off, limit⟩
            dsimp only
            rw [hsstep off limit, hrstep off len]
        · rw [ite_eq_right h32, ite_eq_right h32, hfib_eq h]
end JuliaLean.Proofs.base.multidimensional
