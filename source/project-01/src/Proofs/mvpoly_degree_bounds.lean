import Mathlib
import Proofs.transcendence_degree_bounds_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.C

open abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness MvPolynomial
open roth_type_height_bounds (specialized_dimension)

noncomputable section

abbrev cell_type_transcendence_degree_bounds_3 (n : ℕ) : Type := (Fin n × Fin 9) ⊕ Option (Fin n)

def cell_vector {n : ℕ} (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (g : Fin n → Fin 4 → ℂ) : cell_type_transcendence_degree_bounds_3 n → ℂ :=
  Sum.elim (fun p => ![t p.1, P p.1, Q p.1, R p.1, append_five Q R p.1, g p.1 0, g p.1 1, g p.1 2, g p.1 3] p.2) w

def restrict_derivation_transcendence_degree_bounds_3 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    have h0 : D (c : ℂ) = 0 := D.map_algebraMap (⟨c, h c.2⟩ : k)
    rw [Derivation.leibniz, h0]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem restrict_derivation_applies_same_transcendence_degree_bounds_3 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) (z : ℂ) :
    restrict_derivation_transcendence_degree_bounds_3 h D z = D z := rfl

section filtered_ring_structure_witt_verschiebung_filtration
variable {σ R : Type} [CommRing R]
theorem mvpoly_sub_total_degree_bound {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p - q).totalDegree ≤ a := (totalDegree_sub p q).trans (max_le hp hq)
theorem mvpoly_add_total_degree_bound {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)
theorem mvpoly_mul_total_degree_bound {p q : MvPolynomial σ R} (a b : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b)
    (h : a + b ≤ c) : (p * q).totalDegree ≤ c := (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)
theorem mvpoly_pow_total_degree_bound {p : MvPolynomial σ R} (a m : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (h : m * a ≤ c) :
    (p ^ m).totalDegree ≤ c := (totalDegree_pow p m).trans ((Nat.mul_le_mul_left m hp).trans h)
theorem mvpoly_X_total_degree_bound [Nontrivial R] (j : σ) {c : ℕ} (h : 1 ≤ c) : (X j : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_X]
  exact h
theorem mvpoly_C_total_degree_bound (r : R) {c : ℕ} : (C r : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_C]
  exact Nat.zero_le _
end filtered_ring_structure_witt_verschiebung_filtration

theorem ex_growth_inequality (n δ : ℕ) (hδ : 2 ≤ δ) :
    (δ + 2 * (10 * n + 1) + 4) ^ (4 * (2 * (10 * n + 1)) + 8) ^ 2 ^ (2 * (10 * n + 1)) ≤ δ ^ ex n := by
  have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  set a := 2 * (10 * n + 1) with ha
  have h_delta_nonneg_2 : 0 < δ := by omega
  have hB : δ + a + 4 ≤ δ ^ (a + 5) := by
    have h3 : a + 4 + 1 ≤ 2 ^ (a + 4) := h2 _
    calc δ + a + 4 ≤ δ * (a + 5) := by nlinarith
      _ ≤ δ * 2 ^ (a + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ δ * δ ^ (a + 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ _)
      _ = δ ^ (a + 5) := by ring
  have hn := h2 n
  have hc : 4 * a + 8 ≤ 2 ^ (n + 7) := by
    rw [pow_add]
    norm_num
    omega
  have hE : (4 * a + 8) ^ 2 ^ a ≤ 2 ^ ((n + 7) * 2 ^ a) := by
    rw [pow_mul 2 (n + 7) (2 ^ a)]
    exact Nat.pow_le_pow_left hc _
  have hd : (n + 7) * (2 ^ a + 1) ≤ 2 ^ 2 ^ (n + 8) := by
    have h4 : n + 7 ≤ 2 ^ (n + 3) := by rw [pow_add]; norm_num; omega
    have h5 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    have reduction_coordinate_height_dichotomy : n + 3 + (a + 1) ≤ 2 ^ (n + 8) := by rw [pow_add]; norm_num; omega
    calc (n + 7) * (2 ^ a + 1) ≤ 2 ^ (n + 3) * 2 ^ (a + 1) := Nat.mul_le_mul h4 h5
      _ = 2 ^ (n + 3 + (a + 1)) := (pow_add 2 (n + 3) (a + 1)).symm
      _ ≤ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) reduction_coordinate_height_dichotomy
  have hex : transcendence_approximation_main.ex n = 2 ^ 2 ^ 2 ^ (n + 8) := rfl
  calc (δ + a + 4) ^ (4 * a + 8) ^ 2 ^ a ≤ (δ ^ (a + 5)) ^ (4 * a + 8) ^ 2 ^ a := Nat.pow_le_pow_left hB _
    _ = δ ^ ((a + 5) * (4 * a + 8) ^ 2 ^ a) := by rw [← pow_mul]
    _ ≤ δ ^ transcendence_approximation_main.ex n := Nat.pow_le_pow_right h_delta_nonneg_2 (by
        rw [hex]
        calc (a + 5) * (4 * a + 8) ^ 2 ^ a ≤ 2 ^ (n + 7) * 2 ^ ((n + 7) * 2 ^ a) := Nat.mul_le_mul (by omega) hE
          _ = 2 ^ ((n + 7) * (2 ^ a + 1)) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hd)

theorem elliptic_derivation_approximation_main (h_deriv_approx_existence : derivation_approximation_existence_transcendence_approximation_main) (nonvanishing_log_representation : godel_class_exists) : elliptic_derivation_approximation_property := by
  intro n δ K k x J T1 I h_field_le pos hδ
  classical
  have orthogonality_condition := pos.homogeneous_independent_count_bound
  have hKc : Countable K :=
    Function.Injective.countable (f := fun c : K => (⟨c, h_field_le c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨D, t, P, Q, R, w, a, g, hxr, hper⟩ := nonvanishing_log_representation n k x J T1 I pos
  have hcard : 2 * Fintype.card (cell_type_transcendence_degree_bounds_3 n) ≤ 2 * (10 * n + 1) := by
    simp only [cell_type_transcendence_degree_bounds_3, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  obtain ⟨intermediate_field_witness, η, D', h_delta_cases, hδ1, h_degree_estimate⟩ := h_deriv_approx_existence K (cell_type_transcendence_degree_bounds_3 n) (2 * (10 * n + 1)) (δ + 2 * (10 * n + 1) + 4)
    (cell_vector t P Q R w g) (restrict_derivation_transcendence_degree_bounds_3 h_field_le D) hKc hcard (by omega) (by omega)
  obtain ⟨var_index_type, D'', hC, size_l_bound, h_integral_closure_prop, h_pq_factorization⟩ := transcendence_approximation_main.R.derivation_kernel_is_alg_closed D'
  set y := cell_vector t P Q R w g with h_y_def_2
  set embed_real_to_lattice : cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n → ℂ := Sum.elim η fun j => D' (η j) with h_le_y_prime
  set three_way_index_sum_type : cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n → ℂ := Sum.elim y fun j => restrict_derivation_transcendence_degree_bounds_3 h_field_le D (y j) with h_transform_inv_cancel
  have fwd : ∀ G : MvPolynomial (cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n) K, G.totalDegree ≤ 4 → aeval three_way_index_sum_type G = 0 → aeval embed_real_to_lattice G = 0 :=
    fun G hG hz => h_degree_estimate.2.1 G (hG.trans (by omega)) hz
  have bwd : ∀ G : MvPolynomial (cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n) K, aeval embed_real_to_lattice G = 0 → aeval three_way_index_sum_type G = 0 := fun G hz => h_degree_estimate.1 G hz
  let subtype_injection : cell_type_transcendence_degree_bounds_3 n → MvPolynomial (cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n) K := fun j => X (Sum.inl j)
  let dX : cell_type_transcendence_degree_bounds_3 n → MvPolynomial (cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n) K := fun j => X (Sum.inr j)
  have h_aeval_eq_eta : ∀ j, aeval embed_real_to_lattice (subtype_injection j) = η j := fun j => by simp [subtype_injection, embed_real_to_lattice]
  have h_d_le_ypow : ∀ j, aeval embed_real_to_lattice (dX j) = D' (η j) := fun j => by simp [dX, embed_real_to_lattice]
  have h_v_in_z : ∀ j, aeval three_way_index_sum_type (subtype_injection j) = y j := fun j => by simp [subtype_injection, three_way_index_sum_type]
  have h_d_exists : ∀ j, aeval three_way_index_sum_type (dX j) = D (y j) := fun j => by simp [dX, three_way_index_sum_type, restrict_derivation_applies_same_transcendence_degree_bounds_3]
  let combined_symplectic_specialization_result : Fin n → Fin 9 → cell_type_transcendence_degree_bounds_3 n := fun i e => Sum.inl (i, e)
  have x_var_high : ∀ i, y (combined_symplectic_specialization_result i 0) = t i ∧ y (combined_symplectic_specialization_result i 1) = P i ∧ y (combined_symplectic_specialization_result i 2) = Q i ∧ y (combined_symplectic_specialization_result i 3) = R i ∧
      y (combined_symplectic_specialization_result i 4) = append_five Q R i ∧ y (combined_symplectic_specialization_result i 5) = g i 0 ∧ y (combined_symplectic_specialization_result i 6) = g i 1 ∧ y (combined_symplectic_specialization_result i 7) = g i 2 ∧
      y (combined_symplectic_specialization_result i 8) = g i 3 := fun i => by simp [h_y_def_2, cell_vector, combined_symplectic_specialization_result]
  have linearized_direction_value : ∀ o, y (Sum.inr o) = w o := fun o => rfl
  have h_cubic_neq_square : ∀ i, η (combined_symplectic_specialization_result i 2) ^ 3 ≠ η (combined_symplectic_specialization_result i 3) ^ 2 := by
    intro i h0
    have h1 := bwd (subtype_injection (combined_symplectic_specialization_result i 2) ^ 3 - subtype_injection (combined_symplectic_specialization_result i 3) ^ 2) (by
      simp only [map_sub, map_pow, h_aeval_eq_eta]
      rw [h0, sub_self])
    simp only [map_sub, map_pow, h_v_in_z, (x_var_high i).2.2.1, (x_var_high i).2.2.2.1] at h1
    exact (hper i).1.1 (sub_eq_zero.mp h1)
  have h_singleton_seq : ∀ i, i ∉ J → D' (η (combined_symplectic_specialization_result i 0)) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (dX (combined_symplectic_specialization_result i 0)) (by rw [h_d_le_ypow]; exact h0)
    rw [h_d_exists, (x_var_high i).1] at h1
    exact hi (((hper i).2.1).mp h1)
  have den_le_n : ∀ i, i ∉ J → η (combined_symplectic_specialization_result i 7) * η (Sum.inr (a i)) + η (combined_symplectic_specialization_result i 8) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (subtype_injection (combined_symplectic_specialization_result i 7) * subtype_injection (Sum.inr (a i)) + subtype_injection (combined_symplectic_specialization_result i 8)) (by
      simp only [map_add, map_mul, h_aeval_eq_eta]
      exact h0)
    simp only [map_add, map_mul, h_v_in_z, (x_var_high i).2.2.2.2.2.2.2.1, (x_var_high i).2.2.2.2.2.2.2.2, linearized_direction_value] at h1
    exact ((hper i).2.2.2 hi).2.1 h1
  have hx' : ∀ i, η (combined_symplectic_specialization_result i 4) * (η (combined_symplectic_specialization_result i 2) ^ 3 - η (combined_symplectic_specialization_result i 3) ^ 2) - 1728 * η (combined_symplectic_specialization_result i 2) ^ 3 = 0 := by
    intro i
    have total_coeff_degree : (subtype_injection (combined_symplectic_specialization_result i 4) * (subtype_injection (combined_symplectic_specialization_result i 2) ^ 3 - subtype_injection (combined_symplectic_specialization_result i 3) ^ 2) -
        MvPolynomial.C 1728 * subtype_injection (combined_symplectic_specialization_result i 2) ^ 3).totalDegree ≤ 4 := by
      apply mvpoly_sub_total_degree_bound
      · refine mvpoly_mul_total_degree_bound 1 3 (mvpoly_X_total_degree_bound _ le_rfl) ?_ le_rfl
        exact mvpoly_sub_total_degree_bound (mvpoly_pow_total_degree_bound 1 3 (mvpoly_X_total_degree_bound _ le_rfl) le_rfl) (mvpoly_pow_total_degree_bound 1 2 (mvpoly_X_total_degree_bound _ le_rfl) (by norm_num))
      · exact mvpoly_mul_total_degree_bound 0 3 (mvpoly_C_total_degree_bound _) (mvpoly_pow_total_degree_bound 1 3 (mvpoly_X_total_degree_bound _ le_rfl) le_rfl) (by norm_num)
    have hz : aeval three_way_index_sum_type (subtype_injection (combined_symplectic_specialization_result i 4) * (subtype_injection (combined_symplectic_specialization_result i 2) ^ 3 - subtype_injection (combined_symplectic_specialization_result i 3) ^ 2) -
        MvPolynomial.C 1728 * subtype_injection (combined_symplectic_specialization_result i 2) ^ 3) = 0 := by
      simp only [map_sub, map_mul, map_pow, h_v_in_z, aeval_C, (x_var_high i).2.2.1, (x_var_high i).2.2.2.1, (x_var_high i).2.2.2.2.1]
      have kernel_nonzero : Q i ^ 3 - R i ^ 2 ≠ 0 := sub_ne_zero.mpr (hper i).1.1
      rw [append_five, div_mul_cancel₀ _ kernel_nonzero]
      have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
      simp only [IntermediateField.algebraMap_apply, e]
      ring
    have h1 := fwd _ total_coeff_degree hz
    simp only [map_sub, map_mul, map_pow, h_aeval_eq_eta, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
    rw [e] at h1
    exact h1
  have bounded_rational_projection_from_linear_map : ((4 : K) : ℂ) = 4 := map_ofNat (algebraMap K ℂ) 4
  have nonzero_weight_existence_main_implication_chains_2 : ((6 : K) : ℂ) = 6 := map_ofNat (algebraMap K ℂ) 6
  have r1 : ∀ i, D' (η (combined_symplectic_specialization_result i 1)) = D' (η (combined_symplectic_specialization_result i 0)) * (η (combined_symplectic_specialization_result i 1) ^ 2 - η (combined_symplectic_specialization_result i 2)) := by
    intro i
    have h1 := fwd (dX (combined_symplectic_specialization_result i 1) - dX (combined_symplectic_specialization_result i 0) * (subtype_injection (combined_symplectic_specialization_result i 1) ^ 2 - subtype_injection (combined_symplectic_specialization_result i 2)))
      (mvpoly_sub_total_degree_bound (mvpoly_X_total_degree_bound _ (by norm_num)) (mvpoly_mul_total_degree_bound 1 2 (mvpoly_X_total_degree_bound _ le_rfl)
        (mvpoly_sub_total_degree_bound (mvpoly_pow_total_degree_bound 1 2 (mvpoly_X_total_degree_bound _ le_rfl) le_rfl) (mvpoly_X_total_degree_bound _ (by norm_num))) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_v_in_z, h_d_exists, (x_var_high i).1, (x_var_high i).2.1, (x_var_high i).2.2.1]
        rw [(hper i).1.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, h_aeval_eq_eta, h_d_le_ypow] at h1
    exact sub_eq_zero.mp h1
  have r2 : ∀ i, D' (η (combined_symplectic_specialization_result i 2)) = D' (η (combined_symplectic_specialization_result i 0)) * (4 * (η (combined_symplectic_specialization_result i 1) * η (combined_symplectic_specialization_result i 2) - η (combined_symplectic_specialization_result i 3))) := by
    intro i
    have h1 := fwd (dX (combined_symplectic_specialization_result i 2) - dX (combined_symplectic_specialization_result i 0) * (MvPolynomial.C 4 * (subtype_injection (combined_symplectic_specialization_result i 1) * subtype_injection (combined_symplectic_specialization_result i 2) - subtype_injection (combined_symplectic_specialization_result i 3))))
      (mvpoly_sub_total_degree_bound (mvpoly_X_total_degree_bound _ (by norm_num)) (mvpoly_mul_total_degree_bound 1 2 (mvpoly_X_total_degree_bound _ le_rfl)
        (mvpoly_mul_total_degree_bound 0 2 (mvpoly_C_total_degree_bound _) (mvpoly_sub_total_degree_bound (mvpoly_mul_total_degree_bound 1 1 (mvpoly_X_total_degree_bound _ le_rfl) (mvpoly_X_total_degree_bound _ le_rfl) le_rfl) (mvpoly_X_total_degree_bound _ (by norm_num)))
          le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_v_in_z, h_d_exists, aeval_C, IntermediateField.algebraMap_apply, bounded_rational_projection_from_linear_map,
          (x_var_high i).1, (x_var_high i).2.1, (x_var_high i).2.2.1, (x_var_high i).2.2.2.1]
        rw [(hper i).1.2.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, h_aeval_eq_eta, h_d_le_ypow, aeval_C, IntermediateField.algebraMap_apply, bounded_rational_projection_from_linear_map] at h1
    exact sub_eq_zero.mp h1
  have real_inequality_convexity : ∀ i, D' (η (combined_symplectic_specialization_result i 3)) = D' (η (combined_symplectic_specialization_result i 0)) * (6 * (η (combined_symplectic_specialization_result i 1) * η (combined_symplectic_specialization_result i 3) - η (combined_symplectic_specialization_result i 2) ^ 2)) := by
    intro i
    have h1 := fwd (dX (combined_symplectic_specialization_result i 3) - dX (combined_symplectic_specialization_result i 0) * (MvPolynomial.C 6 * (subtype_injection (combined_symplectic_specialization_result i 1) * subtype_injection (combined_symplectic_specialization_result i 3) - subtype_injection (combined_symplectic_specialization_result i 2) ^ 2)))
      (mvpoly_sub_total_degree_bound (mvpoly_X_total_degree_bound _ (by norm_num)) (mvpoly_mul_total_degree_bound 1 2 (mvpoly_X_total_degree_bound _ le_rfl)
        (mvpoly_mul_total_degree_bound 0 2 (mvpoly_C_total_degree_bound _) (mvpoly_sub_total_degree_bound (mvpoly_mul_total_degree_bound 1 1 (mvpoly_X_total_degree_bound _ le_rfl) (mvpoly_X_total_degree_bound _ le_rfl) le_rfl)
          (mvpoly_pow_total_degree_bound 1 2 (mvpoly_X_total_degree_bound _ le_rfl) le_rfl)) le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, h_v_in_z, h_d_exists, aeval_C, IntermediateField.algebraMap_apply, nonzero_weight_existence_main_implication_chains_2,
          (x_var_high i).1, (x_var_high i).2.1, (x_var_high i).2.2.1, (x_var_high i).2.2.2.1]
        rw [(hper i).1.2.2.2]
        ring)
    simp only [map_sub, map_mul, map_pow, h_aeval_eq_eta, h_d_le_ypow, aeval_C, IntermediateField.algebraMap_apply, nonzero_weight_existence_main_implication_chains_2] at h1
    exact sub_eq_zero.mp h1
  have hg' : ∀ i (e : Fin 4), D' (η (combined_symplectic_specialization_result i (e.natAdd 5))) = 0 := by
    intro i e
    have h1 := fwd (dX (combined_symplectic_specialization_result i (e.natAdd 5))) (mvpoly_X_total_degree_bound _ (by norm_num)) (by
      rw [h_d_exists]
      fin_cases e
      · show D (y (combined_symplectic_specialization_result i 5)) = 0
        rw [(x_var_high i).2.2.2.2.2.1]; exact (hper i).2.2.1 0
      · show D (y (combined_symplectic_specialization_result i 6)) = 0
        rw [(x_var_high i).2.2.2.2.2.2.1]; exact (hper i).2.2.1 1
      · show D (y (combined_symplectic_specialization_result i 7)) = 0
        rw [(x_var_high i).2.2.2.2.2.2.2.1]; exact (hper i).2.2.1 2
      · show D (y (combined_symplectic_specialization_result i 8)) = 0
        rw [(x_var_high i).2.2.2.2.2.2.2.2]; exact (hper i).2.2.1 3)
    rwa [h_d_le_ypow] at h1
  have symplectic_eta_identity : ∀ i, i ∉ J → η (combined_symplectic_specialization_result i 0) * (η (combined_symplectic_specialization_result i 7) * η (Sum.inr (a i)) + η (combined_symplectic_specialization_result i 8)) =
      η (combined_symplectic_specialization_result i 5) * η (Sum.inr (a i)) + η (combined_symplectic_specialization_result i 6) := by
    intro i hi
    have h1 := fwd (subtype_injection (combined_symplectic_specialization_result i 0) * (subtype_injection (combined_symplectic_specialization_result i 7) * subtype_injection (Sum.inr (a i)) + subtype_injection (combined_symplectic_specialization_result i 8)) -
        (subtype_injection (combined_symplectic_specialization_result i 5) * subtype_injection (Sum.inr (a i)) + subtype_injection (combined_symplectic_specialization_result i 6)))
      (mvpoly_sub_total_degree_bound (mvpoly_mul_total_degree_bound 1 2 (mvpoly_X_total_degree_bound _ le_rfl) (mvpoly_add_total_degree_bound (mvpoly_mul_total_degree_bound 1 1 (mvpoly_X_total_degree_bound _ le_rfl) (mvpoly_X_total_degree_bound _ le_rfl) le_rfl)
        (mvpoly_X_total_degree_bound _ (by norm_num))) (by norm_num))
        (mvpoly_add_total_degree_bound (mvpoly_mul_total_degree_bound 1 1 (mvpoly_X_total_degree_bound _ le_rfl) (mvpoly_X_total_degree_bound _ le_rfl) (by norm_num)) (mvpoly_X_total_degree_bound _ (by norm_num))))
      (by
        simp only [map_sub, map_mul, map_add, h_v_in_z, linearized_direction_value, (x_var_high i).1, (x_var_high i).2.2.2.2.2.1, (x_var_high i).2.2.2.2.2.2.1,
          (x_var_high i).2.2.2.2.2.2.2.1, (x_var_high i).2.2.2.2.2.2.2.2]
        rw [((hper i).2.2.2 hi).2.2]
        ring)
    simp only [map_sub, map_mul, map_add, h_aeval_eq_eta] at h1
    exact sub_eq_zero.mp h1
  have hx0 : ∀ i, i ∈ J → D' (η (combined_symplectic_specialization_result i 4)) = 0 := by
    intro i hi
    obtain ⟨C0, -, valuation_compat_3, -⟩ := transcendence_approximation_main.R.derivation_kernel_is_alg_closed D
    have h_di_zero : D (t i) = 0 := ((hper i).2.1).mpr hi
    have h_log_height_nonneg_2 : Q i ∈ C0 := (valuation_compat_3 _).mpr (by rw [(hper i).1.2.2.1, h_di_zero, zero_mul])
    have r_nonneg : R i ∈ C0 := (valuation_compat_3 _).mpr (by rw [(hper i).1.2.2.2, h_di_zero, zero_mul])
    have hxm : append_five Q R i ∈ C0 := by
      rw [append_five]
      exact div_mem (mul_mem (ofNat_mem C0 1728) (pow_mem h_log_height_nonneg_2 3)) (sub_mem (pow_mem h_log_height_nonneg_2 3) (pow_mem r_nonneg 2))
    have h1 := fwd (dX (combined_symplectic_specialization_result i 4)) (mvpoly_X_total_degree_bound _ (by norm_num)) (by
      rw [h_d_exists, (x_var_high i).2.2.2.2.1]
      exact (valuation_compat_3 _).mp hxm)
    rwa [h_d_le_ypow] at h1
  have hc := transcendence_approximation_main.R.predicate_reindex (f := fun i : Fin n => (Sum.inl (combined_symplectic_specialization_result i 4) : cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n))
    (fun i j h => by simpa [combined_symplectic_specialization_result] using h) h_degree_estimate
  have e1 : (embed_real_to_lattice ∘ fun i : Fin n => (Sum.inl (combined_symplectic_specialization_result i 4) : cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n)) = fun i => η (combined_symplectic_specialization_result i 4) := rfl
  have e2 : (three_way_index_sum_type ∘ fun i : Fin n => (Sum.inl (combined_symplectic_specialization_result i 4) : cell_type_transcendence_degree_bounds_3 n ⊕ cell_type_transcendence_degree_bounds_3 n)) = append_five Q R :=
    funext fun i => (x_var_high i).2.2.2.2.1
  rw [e1, e2] at hc
  refine ⟨intermediate_field_witness, var_index_type, D'', fun i => η (combined_symplectic_specialization_result i 0), fun i => η (combined_symplectic_specialization_result i 1), fun i => η (combined_symplectic_specialization_result i 2), fun i => η (combined_symplectic_specialization_result i 3),
    fun o => η (Sum.inr o), a, fun i => η (combined_symplectic_specialization_result i 4), hδ1.trans (ex_growth_inequality n δ hδ), ?_, h_pq_factorization, ?_, ?_, ?_, ?_,
    h_cubic_neq_square, ?_, ?_, ?_⟩
  · intro z
    rw [hC z, size_l_bound]
  · intro c
    exact (hC _).mpr (D'.map_algebraMap c)
  · refine ⟨fun G hG => ?_, fun G hd hG => ?_, hc.2.2⟩
    · have h1 := hc.1 G hG
      have h2 := (hxr (MvPolynomial.map (IntermediateField.inclusion h_field_le : K →+* k) G)).mp
        (by rw [ideal_geometry_conjectures.Z.polynomial_specialization.aeval_inclusion_compat]; exact h1)
      rwa [ideal_geometry_conjectures.Z.polynomial_specialization.aeval_inclusion_compat] at h2
    · have h1 := (hxr (MvPolynomial.map (IntermediateField.inclusion h_field_le : K →+* k) G)).mpr
        (by rw [ideal_geometry_conjectures.Z.polynomial_specialization.aeval_inclusion_compat]; exact hG)
      rw [ideal_geometry_conjectures.Z.polynomial_specialization.aeval_inclusion_compat] at h1
      exact hc.2.1 G (hd.trans (by omega)) h1
  · funext i
    show η (combined_symplectic_specialization_result i 4) = 1728 * η (combined_symplectic_specialization_result i 2) ^ 3 / (η (combined_symplectic_specialization_result i 2) ^ 3 - η (combined_symplectic_specialization_result i 3) ^ 2)
    rw [eq_div_iff (sub_ne_zero.mpr (h_cubic_neq_square i))]
    linear_combination hx' i
  · intro i hi
    rw [size_l_bound]
    exact h_singleton_seq i hi
  · intro i
    rw [size_l_bound]
    exact ⟨r1 i, r2 i, real_inequality_convexity i⟩
  · intro i hi
    exact (hC _).mpr (hx0 i hi)
  · intro i hi
    refine ⟨((hper i).2.2.2 hi).1, ?_⟩
    have box_power : ∀ e : Fin 4, η (combined_symplectic_specialization_result i (e.natAdd 5)) ∈ IntermediateField.adjoin var_index_type {η (Sum.inr (a i))} := fun e =>
      IntermediateField.algebraMap_mem _ (⟨_, (hC _).mpr (hg' i e)⟩ : var_index_type)
    have box_scalar_multiple := IntermediateField.mem_adjoin_simple_self var_index_type (η (Sum.inr (a i)))
    have ht : η (combined_symplectic_specialization_result i 0) = (η (combined_symplectic_specialization_result i 5) * η (Sum.inr (a i)) + η (combined_symplectic_specialization_result i 6)) /
        (η (combined_symplectic_specialization_result i 7) * η (Sum.inr (a i)) + η (combined_symplectic_specialization_result i 8)) := eq_div_of_mul_eq (den_le_n i hi) (symplectic_eta_identity i hi)
    show η (combined_symplectic_specialization_result i 0) ∈ _
    rw [ht]
    exact div_mem (add_mem (mul_mem (box_power 0) box_scalar_multiple) (box_power 1)) (add_mem (mul_mem (box_power 2) box_scalar_multiple) (box_power 3))

theorem c_implication_chain : derivation_approximation_existence_transcendence_approximation_main → homomorphism_height_bound → godel_class_exists → pairwise_relation_polynomial → separation_implies_finiteness := main_result_extended elliptic_derivation_approximation_main

end

end transcendence_approximation_main.C
