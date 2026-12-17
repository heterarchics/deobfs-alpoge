import Proofs.good_triples_height

set_option autoImplicit false

namespace good_triples_height.OpSubgroupStructure
open approximation_growth_bounds

variable {k k' g g' M M' : ℕ}

theorem tower_one_lower_bound (g : ℕ) : growth_param_conditions (g + 65536) := Nat.le_add_left _ _

theorem Le_antitone (h : OpSubgroupStructure k g M) (l : E k' (g' + 65536) ≤ E k (g + 65536)) : OpSubgroupStructure k' g' M :=
  ⟨h.1, (Nat.factorial_dvd_factorial l).trans h.2⟩

theorem mono (h : OpSubgroupStructure k g M) (hk : k' ≤ k) (hg : g' ≤ g) : OpSubgroupStructure k' g' M :=
  h.Le_antitone ((E_monotone k' (Nat.add_le_add_right hg _)).trans (E_mono_left hk _))

theorem divisibility_lift_from_elements (h : OpSubgroupStructure k g M) (h0 : 0 < M') (d : M ∣ M') : OpSubgroupStructure k g M' := ⟨h0, h.2.trans d⟩

theorem relation_energy_divides_M (h : OpSubgroupStructure k g M) {a : ℕ} (h0 : 0 < a) (l : a ≤ E k (g + 65536)) : a ∣ M :=
  (Nat.dvd_factorial h0 l).trans h.2

theorem le (h : OpSubgroupStructure k g M) : E k (g + 65536) ≤ M := (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)

theorem product_with_multiplier (h : OpSubgroupStructure k g M) : growth_param_conditions M := ((tower_one_lower_bound g).E k).mono h.le

theorem g_le_b (h : OpSubgroupStructure k g M) : g ≤ M := (le_R_implies_le_E k (Nat.le_add_right _ _)).trans h.le

theorem approximate_function (h : OpSubgroupStructure (k + 1) g M) (l : Le 98 (g + 65536) g') : OpSubgroupStructure k g' M :=
  h.Le_antitone (E_add_cancel k 1 _ ▸ E_monotone k (le_one_of_le_enum (tower_one_lower_bound g) (Le.add l Le.rational_num_bound)))

theorem doubling (h : OpSubgroupStructure (k + 1) g M) : OpSubgroupStructure k (g + g) M :=
  h.approximate_function (Le.add (Le.le_of_le_R (Nat.le_add_right _ _)) (Le.le_of_le_R (Nat.le_add_right _ _)))

theorem bounded_succ_instance (h : OpSubgroupStructure (k + 1) g M) : OpSubgroupStructure k (g + 1) M := h.approximate_function (Le.add (Le.le_of_le_R (Nat.le_add_right _ _)) Le.rational_num_bound)

theorem tag_of {P : ℕ → Prop} (h : ∀ M, OpSubgroupStructure k g M → P M) : matrix_quadratic_form_bounds.chain_threshold_structure P :=
  ⟨_, Nat.factorial_pos _, fun M h0 d => h M ⟨h0, d⟩⟩

end good_triples_height.OpSubgroupStructure
