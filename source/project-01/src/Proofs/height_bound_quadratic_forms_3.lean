import Proofs.homogeneous_vanishing_height_3
import Proofs.schmidt_subspace_height
import Proofs.galois_trace_valuation
import Proofs.cardinality_height_bounds

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Height Module NumberField

def height_bound_formula_matrix_quadratic_forms_2 (g d n c s m : ℕ) : ℕ := d * (polynomial_n_r_bound n * (m ^ 2 + (4 ^ g * d + d * (d * degree_bound_formula_matrix_quadratic_forms_2 d) + d)) +
  s + (polynomial_n_r_bound n * d + 1) * (d * (c + (g + 1) * (3 * d * degree_bound_formula_matrix_quadratic_forms_2 d) + (g + 1))))

def height_bound_with_sums (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N c d : ℕ) : ℕ :=
  let n := effective_bound_formula g k N d
  height_bound_formula_matrix_quadratic_forms_2 g d n c (∑ t ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (effective_bound_composition e n (polynomial_n_r_bound n * d + 1)), C m t)
    (vanishing_bound_threshold g (2 * k) (secondary_bound_formula e N d n))

private theorem algebraic_inequality_key_lemma {S d u v w x m h η l : ℝ} (hS : 0 ≤ S) (hd : 0 ≤ d) (hu : 0 ≤ u) (ratio_le_sum_cross : 0 ≤ v) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hη : 0 ≤ η) (hl : 0 ≤ l)
    (key : (S * d + 1) * (h - d * (u + x * l)) ≤ S * (η * m + d * h + (v + d * l) + d) + w * (1 + l)) :
    h ≤ (S * (m + (v + d)) + w + (S * d + 1) * (d * (u + x))) * (η + 1 + l) := by
  have r : 0 ≤ (S * d + 1) * d := by positivity
  have : 0 ≤ S * (m * (1 + l) + v * (η + l) + d * η) + w * η + (S * d + 1) * d * (u * (η + l) + x * (η + 1)) := by
    positivity
  linarith

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c d : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem diophantine_approximation_data_matrix_quadratic_forms.log_height_upper_bound_matrix_quadratic_forms_3 (gauss_norm : elimination_height_bounds.determinant_height_bound_statement e C) (modified_energy_functional : height_inequality_property_matrix_quadratic_forms g N c) (N₀ : N ≠ 0)
    (even : Even N) (k₀ : k ≠ 0) (deg : finrank ℚ L ≤ d) (o : diophantine_approximation_data_matrix_quadratic_forms g N L) {Ω i} (sym_implies : o.Ω = Ω) (hi : o.i = i)
    (D : section_structure K L Ω (2 * k) N) {a : V (Fin g)}
    (hp : ∀ (j : ℕ) (s : L ≃ₐ[K] L), residue_pair_def i (s ∘ o.y j) fun b => D.form s b (j • a))
    (dense : ∀ (κ : Type) (δ : κ → L) (Q : MvPolynomial _ ℂ) n, Q.IsHomogeneous n →
      (∀ j : ℕ, Q.eval (D.trace i δ · (j • a)) = 0) → ∀ x, Q.eval (D.trace i δ · x) = 0) {η : ℝ}
    (function_growth_bounds : o.subquadratic_height_growth η) :
    logHeight (o.y 0) ≤ height_bound_with_sums e C g k N c d * (η + 1 + Real.log |(discr K : ℝ)|) := by
  classical
  subst sym_implies hi
  obtain ⟨n, hn⟩ : ∃ n, n = effective_bound_formula g k N d := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = vanishing_bound_threshold g (2 * k) (secondary_bound_formula e N d n) := ⟨_, rfl⟩
  have d₀ : 0 < finrank K L := finrank_pos
  have is_scalar_tower_map := finrank_mul_finrank ℚ K L
  have d₁ : finrank K L ≤ d := (Nat.le_mul_of_pos_left _ finrank_pos).trans (is_scalar_tower_map.trans_le deg)
  have d₂ : finrank ℚ K ≤ d := (Nat.le_mul_of_pos_right _ d₀).trans (is_scalar_tower_map.trans_le deg)
  obtain ⟨δ, ω, frame⟩ := exists_pair_satisfying_property L
  have hF : degree_bound_formula_matrix_quadratic_forms_2 (finrank ℚ L) ≤ degree_bound_formula_matrix_quadratic_forms_2 d := by
    unfold degree_bound_formula_matrix_quadratic_forms_2
    gcongr
  have ne (j : ℕ) (s) : ∃ l, D.form s l (j • a) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := o.polarization_condition_dual_rational_subgroup j
    obtain ⟨κ', infinite_place_coefficient_data, h'⟩ := hp j s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients o.symm_implies even N₀ (j • o.a))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero infinite_place_coefficient_data fun z => hl ((congrFun h l).trans
      (mul_eq_zero_of_right κ (by simpa using z))))⟩
  choose J left_kernel_of_one_minus_eps using ne 0
  have hE := D.sum_prod 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => left_kernel_of_one_minus_eps s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_satisfies_valuation_bound o.i δ
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[K] L) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_eq_ncard_of_weighted_sum, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, effective_bound_formula, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) d₁)).trans le_self_add
  set h := logHeight (o.y 0) / finrank K L
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h₁ : logHeight (o.y 0) ≤ d * h := by
    rw [← div_mul_cancel₀ (logHeight (o.y 0)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
    gcongr
  have h_complexity_nn := function_growth_bounds.nonneg_s
  have l₀ : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hl : Real.log |(discr K : ℝ)| = l at l₀
  have key := main_height_inequality_matrix_quadratic_forms_2 gauss_norm (o.i.comp (algebraMap K L)) (n := n) (r := polynomial_n_r_bound n * d + 1)
    (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l => D.trace o.i δ l x) (fun x => wronskian_like_matrix (D.trace o.i δ) x)
    (periodic_eigenform_structure.injective_map_on_support o.symm_implies theta hE E₀ hS) (fun j Q hQ z x => homogeneous_poly_euler_derivative_vanishes (fun l => (theta l).c_prime_is_valid) hQ
      (periodic_eigenform_structure.vanishing_on_nonzero_set o.symm_implies theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.trace_nonvanishing o.symm_implies frame N₀ even x.2)
    (fun f => (periodic_eigenform_structure.existence_nonzero_homogeneous_vanishing o.symm_implies theta (by positivity) (even_two_mul k) (by positivity) f).imp
      fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, effective_bound_formula]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold tower_exponent_bound_matrix_quadratic_forms
      gcongr) (hn ▸ le_add_self) (t := fun j : Fin m => ⟨j.1 • a, ne j⟩) (fun j => D.trace_annihilator_evaluation δ (hp j))
    (fun j hj Q hQ z x => dense _ δ Q j hQ (fun i => by
      rcases eq_or_ne j 0 with rfl | j₀
      · have e (x) : Q.eval x = Q.eval 0 := by simpa using (eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ 0 x).symm
        exact (e _).trans ((e _).symm.trans (z ⟨0, hm ▸ Nat.succ_pos _⟩))
      have le : j * (finrank K L * N ^ 2) ≤ secondary_bound_formula e N d n := Nat.mul_le_mul hj (Nat.mul_le_mul_right _ d₁)
      exact (periodic_eigenform_structure.homogeneous_poly_eval theta hQ).vanishing_extension_from_finite_range o.symm_implies (even_two_mul k) (by positivity)
        (by positivity) (fun i hi => z ⟨i, hm ▸ Nat.lt_succ_of_lt (hi.trans_le (by gcongr))⟩) i) x)
    (η := h - d * ((c + (g + 1) * (3 * d * degree_bound_formula_matrix_quadratic_forms_2 d) : ℕ) + (g + 1 : ℕ) * l))
    (μ := η * (m ^ 2 : ℕ) + d * h + ((4 ^ g * d + d * (d * degree_bound_formula_matrix_quadratic_forms_2 d) : ℕ) + d * l)) (by positivity)
    (fun j => by
      have h₂ := hl ▸ frame.log_height_bound_general (K := K) (o.y j)
      have h₃ : (finrank ℚ K : ℝ) * (l + (finrank ℚ L * degree_bound_formula_matrix_quadratic_forms_2 (finrank ℚ L) : ℕ)) ≤
          d * (l + (d * degree_bound_formula_matrix_quadratic_forms_2 d : ℕ)) := by gcongr
      have h₄ := function_growth_bounds.log_height_bound_with_degree N₀ even deg j
      push_cast at h₂ h₃ ⊢
      linarith)
    fun j π hπ => by
      refine le_trans ?_ (hl ▸ D.log_height_lower_bound_from_trace o.symm_implies frame N₀ even modified_energy_functional (o.xi_zero_at_zero ▸ o.polarization_condition_dual_rational_subgroup 0) (hp j) hπ)
      rw [Nat.cast_succ g]
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  rw [hl, Nat.cast_succ, Nat.cast_mul] at key
  rw [height_bound_with_sums, ← hn, ← hm, height_bound_formula_matrix_quadratic_forms_2, Nat.cast_mul d, mul_assoc]
  have sum := Nat.cast_le (α := ℝ).2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun t => ∑ m ∈ Finset.range (effective_bound_composition e n (polynomial_n_r_bound n * d + 1)), C m t)
    (Finset.mem_range.2 (Nat.lt_succ_of_le d₂)))
  have := algebraic_inequality_key_lemma (Nat.cast_nonneg _) d.cast_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_complexity_nn l₀ (key.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add_right (Nat.cast_le.2 d₂) _) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right sum (by positivity))))
  refine h₁.trans (mul_le_mul_of_nonneg_left (this.trans_eq ?_) d.cast_nonneg)
  push_cast
  ring

omit [NumberField K] [IsGalois K L] in
theorem diophantine_approximation_data_matrix_quadratic_forms.subquadratic_height_growth.log_height_iterative_bound {o : diophantine_approximation_data_matrix_quadratic_forms g N L} {η : ℝ} (k : o.subquadratic_height_growth η) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ (c + (1 + c) * height_bound_computation g N d (1 + c * 2 + 4 ^ g * d) ^ 2 : ℕ) * η := by
  obtain ⟨j, hj, high⟩ := o.height_bound_existence_matrix_quadratic_forms_3 g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  generalize height_bound_computation g N d _ = m at hj
  have h_complexity_nn := k.nonneg_s
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have := k.log_height_bound_with_degree N₀ hN hd ⟨j, hj⟩
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

end matrix_quadratic_forms_2
