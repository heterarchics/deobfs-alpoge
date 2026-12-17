import Proofs.gauge_data_framework
import Proofs.discriminant_valuation_bound
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C

theorem implies_effective_nullstellensatz_framework : structure_gauge_data → finite_intermediate_field_bound := fun o => by
  have a : Computable fun s : ℕ => s * s := ((o.closure_under_arithmetic_2 id id).2 Computable.id Computable.id).2.1
  have b : Computable fun s : ℕ => (s * s).factorial := ((o.closure_under_arithmetic_2 _ _).2 a a).2.2.2
  have c : Computable fun s : ℕ => (s * s).factorial + 2 := ((o.closure_under_arithmetic_2 _ fun _ => 2).2 b (Computable.const 2)).1
  exact ⟨fun s => ((s * s).factorial + 2) ^ 4, ((o.closure_under_arithmetic_2 _ fun _ => 4).2 c (Computable.const 4)).2.2.1, fun s K Ω _ _ _ _ _ M l p => valuation_uniqueness_discriminant_bound.from_avg o.traceDual o.hull l p⟩
end ideal_saturation_main_theorems.C
