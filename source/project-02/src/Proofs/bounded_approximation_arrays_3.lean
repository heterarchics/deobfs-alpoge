module

public import Proofs.efficient_domain_existence

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop}

lemma integer_matrix_properties.mono {𝒜 c nR N K param_b_n_k_product s w_field Φ c' n_prime N' K' parameter_phi_prime norm_continuous_comp Φ'} (h : integer_matrix_properties 𝒜 c D nR N K param_b_n_k_product s w_field Φ) (hc : c ≤ c')
    (hR : nR ≤ n_prime) (hN : N ≤ N') (hK : K ≤ K') (hY : param_b_n_k_product ≤ parameter_phi_prime) (hX : w_field ≤ norm_continuous_comp) (hΦ : Φ ≤ Φ') :
    integer_matrix_properties 𝒜 c' D n_prime N' K' parameter_phi_prime s norm_continuous_comp Φ' := by
  obtain ⟨X, _, _, π, Ψ, h_witness_39, ⟨Y, _, e, h_distance_bound_2, comm⟩, state, energy_functional⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h_witness_39.trans hX, ⟨Y, _, e, h_distance_bound_2.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    energy_functional.trans hΦ⟩

lemma integer_matrix_properties.predicate_implies_nonneg {𝒜 c nR N K param_b_n_k_product s w_field Φ} (h : integer_matrix_properties 𝒜 c D nR N K param_b_n_k_product s w_field Φ) : 0 ≤ w_field := by
  obtain ⟨X, _, _, _, _, h_witness_39, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) h_witness_39

lemma integer_matrix_properties.up {𝒜 c q nR N K param_b_n_k_product s w_field Φ} (h : integer_matrix_properties 𝒜 c D nR N K param_b_n_k_product s w_field Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    integer_matrix_properties (𝒜.up q) 0 D nR N K param_b_n_k_product s w_field Φ := by
  obtain ⟨X, _, _, π, Ψ, h_witness_39, sym, state, energy_functional⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h_witness_39, sym, state.up hK hq, energy_functional⟩

lemma augmented_filter_structure.next_composition (𝒜 : augmented_filter_structure) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [augmented_filter_structure.next, Nat.add_assoc]

structure feasibility_condition_bounded_approximation_arrays (𝒜 : augmented_filter_structure) (c nR K param_b_n_k_product s B : ℕ) (w_field : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  finite_invariant_set_exists_valuation_homogeneous_polynomials_3 : c * param_b_n_k_product < 2 ^ s
  nodes : w_field ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ 𝒜.nb
  count_below_r : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ w_field

def inductive_step_condition_bounded_approximation_arrays (hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : augmented_filter_structure) nR N K param_b_n_k_product s (B : ℕ) (w_field Φ : ℝ), 𝒜.valid_encoding_structure_conditional_midpoint_protocol → 𝒜.valid_induction_hypothesis hyp → 𝒜.k + e ≤ 𝒜.km →
    feasibility_condition_bounded_approximation_arrays 𝒜 c' nR K param_b_n_k_product s B w_field → Φ ≤ B ^ 2 → integer_matrix_properties 𝒜 c D nR N K param_b_n_k_product (s + f) w_field Φ →
    integer_matrix_properties (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * param_b_n_k_product) s (w * w_field) (l * Φ + c' * w_field ^ 2)

lemma step_iff_forall_exists {e l w} : inductive_step_bounded_approximation_arrays hyp D D' e l w ↔ ∀ c, ∃ c' f, inductive_step_condition_bounded_approximation_arrays hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K param_b_n_k_product s B w_field Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K param_b_n_k_product s B w_field Φ ok hy hk sd.load sd.finite_invariant_set_exists_valuation_homogeneous_polynomials_3 sd.nodes hΦ sd.index sd.size sd.count_below_r
  · intro 𝒜 nR N K param_b_n_k_product s B w_field Φ ok hy hk h1 h2 h3 hΦ h4 h5 reduction_coordinate_height_dichotomy
    exact h 𝒜 nR N K param_b_n_k_product s B w_field Φ ok hy hk ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ hΦ

namespace feasibility_condition_bounded_approximation_arrays
variable {𝒜 : augmented_filter_structure} {t c nR K param_b_n_k_product s s' B : ℕ} {w_field : ℝ}

lemma feasibility_load_bound (h : feasibility_condition_bounded_approximation_arrays 𝒜 t nR K param_b_n_k_product s B w_field) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma feasibility_size_bound (h : feasibility_condition_bounded_approximation_arrays 𝒜 t nR K param_b_n_k_product s B w_field) (hc : c ≤ t) : c * param_b_n_k_product < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.finite_invariant_set_exists_valuation_homogeneous_polynomials_3

lemma count_with_offset (h : feasibility_condition_bounded_approximation_arrays 𝒜 t nR K param_b_n_k_product s B w_field) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma feasibility_gamma_bound (h : feasibility_condition_bounded_approximation_arrays 𝒜 t nR K param_b_n_k_product s B w_field) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ 𝒜.nb := (Nat.mul_le_mul hn (gamma_monotone_bounded_approximation_arrays hc)).trans h.size

lemma feasibility_sigma_bound (h : feasibility_condition_bounded_approximation_arrays 𝒜 t nR K param_b_n_k_product s B w_field) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ w_field :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.count_below_r

lemma count_below_r_bound_bool (h : feasibility_condition_bounded_approximation_arrays 𝒜 t nR K param_b_n_k_product s B w_field) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ w_field := by
  simpa using h.feasibility_sigma_bound ht

lemma mono (h : feasibility_condition_bounded_approximation_arrays 𝒜 t nR K param_b_n_k_product s B w_field) (hc : c ≤ t) (hs : s ≤ s') : feasibility_condition_bounded_approximation_arrays 𝒜 c nR K param_b_n_k_product s' B w_field where
  load := h.feasibility_load_bound hc
  finite_invariant_set_exists_valuation_homogeneous_polynomials_3 := (h.feasibility_size_bound hc).trans_le (pow_two_mono_sorting_network_permutation_bounds hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.feasibility_gamma_bound (by gcongr) hc
  count_below_r := h.feasibility_sigma_bound hc

end feasibility_condition_bounded_approximation_arrays

structure packing_constraint (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  probabilistic_bound_universal_sigma : l + a ≤ m
  modified_energy_functional : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  energy_functional : a * m + b ≤ t
  count_below_r : b ≤ w * t

lemma packing_constraint_exists {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, packing_constraint l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace packing_constraint
variable {l l' w : ℝ} {a b m t : ℕ} (h : packing_constraint l l' w a b m t)
include h

lemma sum_weighted_bound (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma load_scaled (param_b_n_k_product : ℕ) : b * (a * param_b_n_k_product) ≤ t * param_b_n_k_product := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma count_scaled (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma count_with_offset (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.count_scaled B)) _

lemma iterated_power {𝒜 : augmented_filter_structure} {nR K param_b_n_k_product s B : ℕ} {w_field : ℝ} (sd : feasibility_condition_bounded_approximation_arrays 𝒜 t nR K param_b_n_k_product s B w_field) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ w_field) :
    feasibility_condition_bounded_approximation_arrays (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * param_b_n_k_product) s (m * B) (w * w_field) where
  load := (h.sum_weighted_bound K).trans_lt sd.load
  finite_invariant_set_exists_valuation_homogeneous_polynomials_3 := (h.load_scaled param_b_n_k_product).trans_lt sd.finite_invariant_set_exists_valuation_homogeneous_polynomials_3
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.count_with_offset nR B 𝒜.z).trans sd.index
  size := sd.feasibility_gamma_bound ((Nat.le_add_left _ _).trans (h.count_scaled B)) ((Nat.le_add_left _ _).trans h.load)
  count_below_r := by
    have count_below_r := sd.count_below_r
    push_cast at count_below_r ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.count_below_r (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * w_field := mul_le_mul_of_nonneg_left count_below_r hw0

lemma c_times_c_plus_8_le_C {B : ℕ} {w_field Φ : ℝ} (hl : 0 ≤ l) (h_log_height_nonneg_4 : 0 ≤ w_field) (hX : w_field ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * w_field ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * w_field ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.probabilistic_bound_universal_sigma.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma combined_quadratic_bound {w_field Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ w_field) :
    l' * (l * Φ + a * w_field ^ 2) + b * (w * w_field) ^ 2 ≤ l' * l * Φ + t * w_field ^ 2 := by
  have as_ideal_in_x : w * w_field ≤ w_field := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.energy_functional
  calc l' * (l * Φ + a * w_field ^ 2) + b * (w * w_field) ^ 2 = l' * l * Φ + (a * l' * w_field ^ 2 + b * (w * w_field) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * w_field ^ 2 + b * w_field ^ 2) := by gcongr; exact h.modified_energy_functional
    _ = l' * l * Φ + (a * m + b) * w_field ^ 2 := by ring
    _ ≤ l' * l * Φ + t * w_field ^ 2 := by gcongr

end packing_constraint

lemma inductive_step_condition_bounded_approximation_arrays.id_2 (c : ℕ) : inductive_step_condition_bounded_approximation_arrays hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K param_b_n_k_product s B w_field Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma inductive_step_condition_bounded_approximation_arrays.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : inductive_step_condition_bounded_approximation_arrays hyp D D' e l w c a f)
    (h' : inductive_step_condition_bounded_approximation_arrays hyp D' D'' e' l' w' a b g) (hc : packing_constraint l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : inductive_step_condition_bounded_approximation_arrays hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K param_b_n_k_product s B w_field Φ ok hy hk sd hΦ H
  have hX := H.predicate_implies_nonneg
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K param_b_n_k_product (s + g) B w_field Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.iterated_power sd e hw0 hw hX) (hc.c_times_c_plus_8_le_C hl hX sd.nodes hΦ) first
  rw [augmented_filter_structure.next_composition] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.count_with_offset ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.count_scaled B) _)) (hc.sum_weighted_bound K) (hc.load_scaled param_b_n_k_product)
    (mul_assoc ..).ge (hc.combined_quadratic_bound hw0 hw hX)

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
