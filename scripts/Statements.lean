import Matching

/-! Run with `lake env lean scripts/Statements.lean` after building.
The explicit signatures and axiom reports make the statement boundaries
visible without opening an editor. The full audit is in Audit.lean. -/

-- Theorem 1.1
#check Matching.passes_integral
#check Matching.passes_fractional
-- Theorem 1.2
#check Matching.space_integral
#check Matching.space_fractional
-- The same bounds for algorithms that work on all simple graphs
#check Matching.passes_general
#check Matching.space_general
-- Sharper versions: any success probability and an explicit constant
#check Matching.matching_pass_lower_bound
#check Matching.matching_space_lower_bound
#check Matching.fractional_pass_lower_bound
#check Matching.fractional_space_lower_bound
-- Lemma 4.1
#check Matching.Comm.Lookup.Product.lookup_bound
-- A check of the model: one pass and all edges in memory
#check Matching.FullGraph.exact_one_pass

#print Matching.spaceBound
#print Matching.rate
#print Matching.Legal
#print Matching.Success
#print Matching.GeneralPossible
#print Matching.TapePossible
#print Matching.IsFractional
#print Matching.FractionalSuccess
#print Matching.FractionalPossible

#print axioms Matching.passes_integral
#print axioms Matching.passes_fractional
#print axioms Matching.space_integral
#print axioms Matching.space_fractional
#print axioms Matching.passes_general
#print axioms Matching.space_general
#print axioms Matching.matching_pass_lower_bound
#print axioms Matching.matching_space_lower_bound
#print axioms Matching.fractional_pass_lower_bound
#print axioms Matching.fractional_space_lower_bound
#print axioms Matching.Comm.Lookup.Product.lookup_bound
#print axioms Matching.FullGraph.exact_one_pass
