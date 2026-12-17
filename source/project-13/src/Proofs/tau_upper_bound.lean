import Proofs.valid_weighted_assignment

open scoped NNReal
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open bounded_height_framework.E

variable [size_parameter_class]

theorem tau_upper_bound_transcendence_size_parameter : tau_bounded_by_one := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ size_parameter_class.sz k := by have := size_parameter_class.lam_ge_100 k; omega
  have hM : ∀ m : ι, normalized_index_value x m ≤ 1 := fun m => by
    unfold normalized_index_value
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show node_scale_map x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
