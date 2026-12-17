module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem main_result_89 : radical_uniqueness_implies_equivalence := by
  intro delta_bound_hypothesis
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hc hab => ?_⟩
    rw [← delta_bound_hypothesis]
    exact hK a b c ha hb hab hc
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [delta_bound_hypothesis]
    exact hK a b c ha hb hc hab

end valuation_height_bounds_4
