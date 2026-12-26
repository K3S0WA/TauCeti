# Stabilization obstruction after the coherent-prefix construction

The full-index cutoff now works without cutoff-generator equalities. The next successor step of
Simpson's induction would apply:

```lean
attaching_stabilizes κ D hc hι u hu
```

to the bounded strict-object index `α`. Besides cardinal filteredness, this needs
`EssentiallySmall.{wJ} α`. No such skeleton has been proved. The checked counter-synthesis is in
`checks/smallness.log`:

```text
failed to synthesize instance of type class
  EssentiallySmall.{wJ, max v wJ, max (max u v) wJ} (StrictObjectG h G)
```

A larger-universe instance exists, but the needed `IsCardinalPresentable` hypothesis at `wJ`
does not automatically transfer to it. The short presentation does not solve the problem:
`shortCell` supplies presentable stages and a short index, not an equivalence of strict objects or
full/faithful reconstruction of strict maps. Hence it cannot currently be used to infer essential
smallness. A valid continuation must either construct a small model of bounded strict objects or
prove stabilization over the large filtered index directly. All later induction and Smith steps
remain conditional on that missing ingredient.
