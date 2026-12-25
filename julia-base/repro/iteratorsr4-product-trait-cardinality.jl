function reproduce_iteratorsr4_product_trait_cardinality()
    product = Iterators.product(1:0, Iterators.countfrom())
    @assert Base.IteratorSize(product) isa Base.IsInfinite
    @assert isempty(product)
    @assert length(collect(Iterators.take(product, 3))) == 3
    println("REPRODUCED iteratorsr4-product-trait-cardinality")
end

reproduce_iteratorsr4_product_trait_cardinality()
