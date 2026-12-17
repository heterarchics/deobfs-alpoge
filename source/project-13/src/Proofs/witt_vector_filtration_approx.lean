import Proofs.witt_vector_norm_balls
import Proofs.witt_vector_valuation_3

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds
open bounded_height_framework.V.number_field_p_adic_transfer (specialize unit_criterion_prop independent_pair_structure non_indep_bounded_is_small weighted_sum_product)
open bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_ghost_component_ball_bounds (witt_vector_frobenius_coeff_map witt_frobenius_coeff_formula specialize_eq_map_eval eval_ghost_component poly_weight_monotone)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open Fintype (card)
open bounded_height_framework.algebraic_number_theory_minkowski

private lemma arithmetic_bound_chain_weight_filtration_arithmetic_bounds_3 {g n k c k' : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hc : c ≤ g)
    (hk' : (g + 2) ^ 20 ≤ k') :
    g + n * k + (1 + c * g) ≤ (g + 2) ^ 3 ∧ 2 + n * k ≤ (g + 2) ^ 3 ∧
      2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ (g + 2) ^ 12 ∧ (g + 2) ^ 3 ≤ k' ∧ n * k + 2 ≤ k' := by
  have hnk : n * k ≤ g * g := Nat.mul_le_mul hn hk
  have hcg : c * g ≤ g * g := Nat.mul_le_mul_right _ hc
  have h3 : (g + 2) ^ 3 = g * g * g + 6 * (g * g) + 12 * g + 8 := by ring
  have h_pow_mono : (g + 2) ^ 3 ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have pow_k_eq_16 : 16 ≤ (g + 2) ^ 4 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 4)
  have h_pow_le_pow_5 : (g + 2) ^ 3 ≤ k' := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hk'
  refine ⟨by omega, by omega, ?_, h_pow_le_pow_5, by omega⟩
  calc 2 * (g + 2) ^ 3 + 2 * (g + 2) ^ 8 ≤ 16 * (g + 2) ^ 8 := by omega
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ pow_k_eq_16
    _ = (g + 2) ^ 12 := by ring

private lemma algebraic_identity_decomposition {φ S : Type} [Fintype φ] [DecidableEq φ] [CommRing S] {A : ℕ}
    {q d e M U mu cof x0 den eta_to_nat eval_mod_p_integer_lift eval_exponent_function : S} {y g n0 n1 b v ρ π : φ → S}
    (hde : d * e = 1) (hvb : ∀ f, v f * b f = 1) (den_inverse : den * eta_to_nat = 1)
    (hq : ∀ f, q = e * b f * ρ f + π f)
    (fiber_product_construction : den * ∏ f, b f =
      cof * x0 ^ A * M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f')
    (hM : M * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' =
      U * (∑ f, g f * n0 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f' +
        mu * ∑ f, y f * n1 f ^ A * d * ∏ f' ∈ Finset.univ.erase f, b f'))
    (hP : eval_mod_p_integer_lift = M * ∑ f, y f * n1 f ^ A * ρ f)
    (hQ : eval_exponent_function = ∑ f, g f * n0 f ^ A * ρ f + mu * ∑ f, y f * n1 f ^ A * ρ f) :
    q = eval_mod_p_integer_lift * (cof * x0 ^ A * eta_to_nat) + ∑ f, π f * (cof * x0 ^ A * eta_to_nat * M * y f * n1 f ^ A * d * v f) ∧
      eval_mod_p_integer_lift - U * eval_exponent_function =
        -∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
            f ^ A)) := by
  have hρ : ∀ f, ρ f = d * v f * (q - π f) := fun f => by
    linear_combination (-(d * v f)) * hq f - ρ f * (v f * b f) * hde - ρ f * hvb f
  have hV : ∀ a : φ → S, (∑ f, a f * ∏ f' ∈ Finset.univ.erase f, b f') * ∏ f, v f = ∑ f,
      a f * v f := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : (∏ f' ∈ Finset.univ.erase f, b f') * ∏ f' ∈ Finset.univ.erase f, v f' = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun f' _ => by rw [mul_comm]; exact hvb f'
    rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ f)]
    linear_combination (a f * v f) * h1
  have h_prod_eq_one : (∏ f, b f) * ∏ f, v f = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by rw [mul_comm]; exact hvb f
  have h2 := hV fun f => y f * n1 f ^ A * d
  have h3 := hV fun f => g f * n0 f ^ A * d
  simp only [mul_assoc] at h2 h3
  have hs : ∀ a : φ → S, ∑ f, a f * ρ f = q * ∑ f, a f * (d * v f) - ∑ f,
      π f * (a f * (d * v f)) := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hρ f]; ring
  have hsy := hs fun f => y f * n1 f ^ A
  have hsg := hs fun f => g f * n0 f ^ A
  have h_level_bound : ∑ f, π f * (cof * x0 ^ A * eta_to_nat * M * y f * n1 f ^ A * d * v f) =
      cof * x0 ^ A * eta_to_nat * M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
  have h_sum_eq_8 : ∑ f, π f * (d * v f * (M * y f * n1 f ^ A - U * g f * n0 f ^ A - U * mu * y f * n1
      f ^ A)) =
      M * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) - U * ∑ f, π f * (g f * n0 f ^ A * (d * v f)) -
        U * mu * ∑ f, π f * (y f * n1 f ^ A * (d * v f)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [h_level_bound, h_sum_eq_8]
  simp only [mul_assoc] at hsy hsg fiber_product_construction hM hP hQ h2 h3 ⊢
  constructor
  · linear_combination (-(cof * (x0 ^ A * eta_to_nat))) * hP - cof * (x0 ^ A * (eta_to_nat * M)) * hsy +
      q * (cof * (x0 ^ A * (eta_to_nat * M))) * h2 + q * eta_to_nat * (∏ f, v f) * fiber_product_construction -
      q * (∏ f, b f) * (∏ f, v f) * den_inverse - q * h_prod_eq_one
  · linear_combination hP + M * hsy - U * hQ - U * hsg - U * mu * hsy +
      q * (-M * h2 + U * h3 + U * mu * h2 + (∏ f, v f) * hM)

section y_bound_implies_integral
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {η S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CharP S p]
  (y : η → WittVector p S)

private lemma coeff_in_ideal_witt_vector_valuation_filtration_3 (hn : 0 < n) {c : ℝ} {w : WittVector p S}
    (hw : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y c w) :
    witt_vector_frobenius_coeff_map p n S w ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y c := by
  have h := auxiliary_decomposition_data_height_bound_specialization.level_set_pow p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (hw 0 hn) (p ^ (n - 1))
  rw [witt_frobenius_coeff_formula]
  convert h using 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel, zero_add, pow_one]
  push_cast
  field_simp
  ring

private lemma mapped_teichmuller_in_zero_level (w : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_frobenius_coeff_map p n S (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) w) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 0 := by
  rw [witt_frobenius_coeff_formula, WittVector.map_coeff, ← map_pow]
  exact auxiliary_decomposition_data_height_bound_specialization.algebraMap_in_valuation_zero p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y _

omit [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] in
private lemma multivariable_poly_eval_witt {γ σ : Type} (c : γ → WittVector p S) (z : σ → WittVector p S)
    (F : MvPolynomial (γ ⊕ σ) ℤ) :
    witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom c z F) = eval₂ (Int.castRingHom S)
        (fun a => witt_vector_frobenius_coeff_map p n S (Sum.elim c z a)) F := by
  rw [eval_split_vars_hom, ← RingHom.comp_apply, comp_eval₂Hom, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [CharP S p] in
private lemma polynomial_eval_preserves_filtration_degree {σ : Type} (v : σ → S) (boolean_component_weight : ∀ a, v a ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1)
    (F : MvPolynomial σ ℤ) {g : ℕ} (hF : F.totalDegree ≤ g) :
    eval₂ (Int.castRingHom S) v F ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g := by
  have h : eval₂ (Int.castRingHom S) v F = aeval v (map (Int.castRingHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F) := by
    rw [aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [h]
  refine auxiliary_decomposition_data_height_bound_specialization.aeval_valuation_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y v (fun _ => 1) boolean_component_weight _ fun d hd => ?_
  have total_coeff_degree : d.degree ≤ g := (le_totalDegree (support_map_subset _ _ hd)).trans hF
  have hw : Finsupp.weight (fun _ : σ => (1 : ℝ)) d = (d.degree : ℝ) := by
    rw [Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact_mod_cast total_coeff_degree

omit [CharP S p] in
private lemma coeff_product_in_witt_image {α : Type} (s : Finset α) (f : α → S) {c : ℝ}
    (h : ∀ a ∈ s, f a ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y c) :
    ∏ a ∈ s, f a ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using auxiliary_decomposition_data_height_bound_specialization.identity_in_set_at_zero p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    convert auxiliary_decomposition_data_height_bound_specialization.level_set_mul p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)) using 2
    push_cast
    ring

end y_bound_implies_integral

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]

theorem main_approximation_theorem_witt_vector_valuation_filtration_3_3 (option_ext_witt_vector : graded_valuation_witt_vectors.ramification_existence_statement) (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) (n k g : ℕ)
    (den cof : μ → _) (num : μ → _) (hn : 0 < n)
    (hP : ∀ j, unit_criterion_prop (𝒜.build_witt_vector_data j) (n * k) 0 (den j) (cof j) (num j))
    (hg : n + k + card φ + card μ ≤ g)
    (hb : ∀ j, main_estimates_and_descent g (den j) ∧ main_estimates_and_descent g (cof j) ∧ ∀ l, main_estimates_and_descent g (num j l))
    (p : ℕ) [Fact p.Prime] (c' : Option γ → witt_vector_over_Zp p) (c : γ → witt_vector_over_Zp p)
    (hc : ∀ a, c' (some a) = c' none * c a)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ → ℝ) (s s' : μ → ℝ)
    (hτ : ∀ j, 0 ≤ s j ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧
      τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧ ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j)
    (k' : ℕ) (hk' : (g + 2) ^ 20 ≤ k')
    (S : Type) [Field S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CharP S p]
    (x : tree_lift_data p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ) S) (E : WittVector p S)
    (hE : witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) (specialize c' (∏ j, rename (variable_reindexing_map j) (den j))) * E = 1)
    (hnum : ∀ l, x (.inr l) = E * witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl)
      (specialize c' (rename (variable_reindexing_map l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
          rename (variable_reindexing_map j) (den j))))
    (t : ι → WittVector p S) (analytic_functions_and_graded_rings : WittVector p S)
    (hX : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l)
    (h_one_le_pow_3 : eval_split_vars_hom (fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c a)) t 𝒜.D * analytic_functions_and_graded_rings = 1)
    (hDs : auxiliary_decomposition_data_height_bound_specialization.coeff_bound_witt_vector_valuation_filtration_2 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
        o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ)
      (eval_split_vars_hom (fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c a)) t 𝒜.D))
    (h_witt_vector : ∀ j f, ∃ v ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (fun o :
        Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) (((g + 2) ^ 8 : ℕ) : ℝ),
      v * (eval_split_vars_hom (fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c a)) t (𝒜.β j f)).coeff
          0 ^ p ^ (n - 1) = 1)
    (j : μ) (q : S) (h_submodule : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)
    (hq : ∀ f, q ∈ Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        {(analytic_functions_and_graded_rings * eval_split_vars_hom (fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c a)) t (𝒜.β j f)).coeff
            0 ^ p ^ (n - 1)} *
        auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
          (fun i => analytic_functions_and_graded_rings * eval_split_vars_hom (fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c a)) t (𝒜.z j f i))
              k ⊔ h_submodule) :
    ∃ P R : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × non_indep_bounded_is_small ζ φ),
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' j + (n * k : ℕ) * s j) ∧
          P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k' ∧
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k' ∧
      q ∈ Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P} * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n
          (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) => o.elim E (x ∘ .inl)) k' ⊔
        h_submodule * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) ∧
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (P - localized_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (.inr (j, .inr 0)) * R) ∈
        h_submodule * auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (fun o : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
            o.elim E (x ∘ .inl)) (((g + 2) ^ 12 : ℕ) : ℝ) := by
  classical
  have imag_lower_bound : ∀ a, WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' (some a)) =
      WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' none) * WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c a) :=
    fun a => by rw [hc a, map_mul]
  let cS : Option γ → WittVector p S := fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' a)
  let cc : γ → WittVector p S := fun a => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c a)
  let witt_vec_fn : μ → independent_pair_structure ι φ → WittVector p S := fun i w => x (.inl (Sum.map id (fun w => (i, w)) w))
  have hspec : ∀ i (F : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ),
      witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) (specialize c' (rename (variable_reindexing_map i) F)) = eval_split_vars_hom cS (witt_vec_fn i) F := by
    intro i F
    rw [specialize_eq_map_eval]
    change eval₂ _ _ (rename _ F) = eval₂ _ _ F
    rw [eval₂_rename]
    congr 1
    funext w
    rcases w with a | o | w <;> rfl
  have homogeneous_submodule_as_span : ∀ (s : Finset μ)
      (F : μ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ),
      specialize c' (∏ i ∈ s, F i) = ∏ i ∈ s, specialize c' (F i) := fun s F =>
    map_prod (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F s
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ F G : MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ,
      specialize c' (F * G) = specialize c' F * specialize c' G := fun F G =>
    map_mul (aeval (R := ℤ) (Sum.elim (fun g => C (c' g)) X)) F G
  have H_product_rule : (∏ i, eval_split_vars_hom cS (witt_vec_fn i) (den i)) * E = 1 := by
    simpa only [homogeneous_submodule_as_span, map_prod, hspec] using hE
  set eta_to_nat := E * ∏ i ∈ Finset.univ.erase j, eval_split_vars_hom cS (witt_vec_fn i) (den i) with h_split_vars_def
  have den_inverse : eval_split_vars_hom cS (witt_vec_fn j) (den j) * eta_to_nat = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => eval_split_vars_hom cS (witt_vec_fn i) (den i))
      (Finset.mem_univ j)] at H_product_rule
    linear_combination H_product_rule
  have hw : ∀ l, x (.inr (j, l)) = eta_to_nat * eval_split_vars_hom cS (witt_vec_fn j) (num j l) := fun l => by
    rw [hnum (j, l)]
    simp only [aeval_homogeneous_scaling_span_integrality_transcendence, homogeneous_submodule_as_span, map_mul, map_prod, hspec]
    ring
  have hden : IsUnit (eval_split_vars_hom cS (witt_vec_fn j) (den j)) := IsUnit.of_mul_eq_one _ den_inverse
  have den_le_n : ∀ l, eval_split_vars_hom cS (witt_vec_fn j) (den j) * x (.inr (j, l)) = eval_split_vars_hom cS (witt_vec_fn j) (num j l) :=
      fun l => by
    rw [hw l]
    linear_combination eval_split_vars_hom cS (witt_vec_fn j) (num j l) * den_inverse
  obtain ⟨-, fiber_product_construction, h_aeval_eq_zero⟩ := (hP j (WittVector p S) cS (witt_vec_fn j)).2 cc t 0 imag_lower_bound (fun l => hX l)
    (by simp [multivariate_polynomial_data_witt_vector_valuation_filtration_3.build_witt_vector_data, poly_eval_via_split_hom])
  obtain ⟨hz, hM⟩ := (h_aeval_eq_zero hden (fun l => x (.inr (j, l)))).1 den_le_n
  simp only [multivariate_polynomial_data_witt_vector_valuation_filtration_3.build_witt_vector_data, poly_eval_via_split_hom, Polynomial.eval₂_C, pow_zero, mul_one] at fiber_product_construction hz hM
  have hR : ∀ f, ∃ elementary_transform_set ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k, ∃ h_witness_17 ∈ h_submodule,
      q = witt_vector_frobenius_coeff_map p n S (analytic_functions_and_graded_rings * eval_split_vars_hom cc t (𝒜.β j f)) *
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => analytic_functions_and_graded_rings * eval_split_vars_hom cc t (𝒜.z j f i)) elementary_transform_set + h_witness_17 := by
    intro f
    obtain ⟨a, ha, h_witness_17, mem_sup_witness, rfl⟩ := Submodule.mem_sup.1 (hq f)
    obtain ⟨z, ⟨elementary_transform_set, h_mem_span, rfl⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 ha
    exact ⟨elementary_transform_set, h_mem_span, h_witness_17, mem_sup_witness, rfl⟩
  choose R h_intro_var_25 π hπ q_ne_zero_x using hR
  obtain ⟨P, Q, symplectic_period_result, hP1, h_q_plus_one_bound, complex_sign_to_zmod2⟩ := existence_of_P_Q_decomposition option_ext_witt_vector p n k hn j R h_intro_var_25 τ (s j) (s' j) (hτ j)
  have morphism_evaluation_at_points : ∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
      x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * (analytic_functions_and_graded_rings * eval_split_vars_hom cc t (𝒜.z j f i)) := by
    intro f b i
    have h1 : eval_split_vars_hom cc t 𝒜.D * x (.inr (j, some (f, b, i))) =
        x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * eval_split_vars_hom cc t (𝒜.z j f i) := hz f b i
    linear_combination analytic_functions_and_graded_rings * h1 - x (.inr (j, some (f, b, i))) * h_one_le_pow_3
  obtain ⟨neg_j_matrix_linear_form, h_zmod2⟩ := complex_sign_to_zmod2 S x (fun f i => analytic_functions_and_graded_rings * eval_split_vars_hom cc t (𝒜.z j f i)) morphism_evaluation_at_points
  choose v boolean_component_weight hvb using h_witt_vector j
  have h_place_height_2 : ∀ w : WittVector p S, witt_vector_zero_coeff_pow p n w = witt_vector_frobenius_coeff_map p n S w := fun _ => rfl
  simp only [h_place_height_2] at neg_j_matrix_linear_form h_zmod2
  have fiber_product_exists := congrArg (witt_vector_frobenius_coeff_map p n S) fiber_product_construction
  have hM' := congrArg (witt_vector_frobenius_coeff_map p n S) hM
  simp only [weighted_sum_product, map_mul, map_pow, map_prod, map_sum, map_add] at fiber_product_exists hM'
  simp only [independent_pair_structure.pair_with_bool, ite_true, ite_false, Bool.false_eq_true] at fiber_product_exists hM'
  have hde : witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cc t 𝒜.D) * witt_vector_frobenius_coeff_map p n S analytic_functions_and_graded_rings = 1 := by rw [← map_mul, h_one_le_pow_3, map_one]
  have h_coeff_product_eq_one : witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cS (witt_vec_fn j) (den j)) * witt_vector_frobenius_coeff_map p n S eta_to_nat = 1 := by
    rw [← map_mul, den_inverse, map_one]
  obtain ⟨cross_product_proportionality, graded_eigenvector_fixed⟩ := algebraic_identity_decomposition (A := n * k) (q := q) (d := witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cc t 𝒜.D))
    (e := witt_vector_frobenius_coeff_map p n S analytic_functions_and_graded_rings) (M := witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inr 1)))))
    (U := witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inr 0))))) (mu := witt_vector_frobenius_coeff_map p n S (x (.inr (j, none))))
    (cof := witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cS (witt_vec_fn j) (cof j))) (x0 := witt_vector_frobenius_coeff_map p n S (x (.inl (.inl none))))
    (den := witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cS (witt_vec_fn j) (den j))) (eta_to_nat := witt_vector_frobenius_coeff_map p n S eta_to_nat)
    (eval_mod_p_integer_lift := ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P) (eval_exponent_function := ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x Q)
    (y := fun f => witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inl (f, 2))))))
    (g := fun f => witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inl (f, 3))))))
    (n0 := fun f => witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inl (f, 0))))))
    (n1 := fun f => witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inl (f, 1))))))
    (b := fun f => witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cc t (𝒜.β j f))) (v := v)
    (ρ := fun f => ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => analytic_functions_and_graded_rings * eval_split_vars_hom cc t (𝒜.z j f i)) (R f)) (π := π)
    hde hvb h_coeff_product_eq_one (fun f => by rw [q_ne_zero_x f, map_mul]) fiber_product_exists hM' neg_j_matrix_linear_form h_zmod2
  set y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  have hgen : ∀ l, witt_vector_frobenius_coeff_map p n S (x (.inl l)) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 := fun l =>
    coeff_in_ideal_witt_vector_valuation_filtration_3 y hn (auxiliary_decomposition_data_height_bound_specialization.ghost_component_valuation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (some l))
  have h_witt_in_filter : witt_vector_frobenius_coeff_map p n S E ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y 1 :=
    coeff_in_ideal_witt_vector_valuation_filtration_3 y hn (auxiliary_decomposition_data_height_bound_specialization.ghost_component_valuation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y none)
  have coefficients_realizable_as_mvpolynomials : ∀ i (F : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ), F.totalDegree ≤ g →
      witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cS (witt_vec_fn i) F) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y g := by
    intro i F hF
    rw [multivariable_poly_eval_witt]
    refine polynomial_eval_preserves_filtration_degree y _ (fun a => ?_) F hF
    rcases a with a | w
    · exact auxiliary_decomposition_data_height_bound_specialization.set_monotone_in_radius_gauss_norm_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y zero_le_one (mapped_teichmuller_in_zero_level y (c' a))
    · exact hgen _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hμ : ((Finset.univ.erase j).card : ℝ) ≤ card μ := by exact_mod_cast Finset.card_le_univ _
  have witt_frobenius_in_filter : witt_vector_frobenius_coeff_map p n S eta_to_nat ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (1 + card μ * g) := by
    rw [h_split_vars_def, map_mul, map_prod]
    refine auxiliary_decomposition_data_height_bound_specialization.set_monotone_in_radius_gauss_norm_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ?_ (auxiliary_decomposition_data_height_bound_specialization.level_set_mul p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y h_witt_in_filter
      (coeff_product_in_witt_image y _ _ fun i _ => coefficients_realizable_as_mvpolynomials i _ (hb i).1.1))
    have := mul_le_mul_of_nonneg_right hμ hg0
    linarith
  obtain ⟨hT, iterated_tower_bounds_2, h12, h_pow_le_pow_5, transfer_prop_a⟩ := 
    arithmetic_bound_chain_weight_filtration_arithmetic_bounds_3 (g := g) (n := n) (k := k) (c := card μ) (by omega) (by omega) (by omega) hk'
  have h_sum_cube_bound : (g : ℝ) + ((n * k : ℕ) : ℝ) + (1 + card μ * g) ≤ ((g + 2) ^ 3 : ℕ) := by
    exact_mod_cast hT
  have h_nat_bound : (2 : ℝ) + ((n * k : ℕ) : ℝ) ≤ ((g + 2) ^ 3 : ℕ) := by exact_mod_cast iterated_tower_bounds_2
  have bounded_order_property_holds : 2 * (((g + 2) ^ 3 : ℕ) : ℝ) + 2 * (((g + 2) ^ 8 : ℕ) : ℝ) ≤ ((g + 2) ^ 12 : ℕ) := by
    exact_mod_cast h12
  have cube_bound_k : (((g + 2) ^ 3 : ℕ) : ℝ) ≤ k' := by exact_mod_cast h_pow_le_pow_5
  have rk : ((n * k + 2 : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast transfer_prop_a
  have h_nk_nonneg : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have mono := auxiliary_decomposition_data_height_bound_specialization.set_monotone_in_radius_gauss_norm_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y
  have mul := fun {a b : ℝ} {u w : S} (hu : u ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y a)
    (hw : w ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y b) => auxiliary_decomposition_data_height_bound_specialization.level_set_mul p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y hu hw
  have house_pow_le_pow_house := fun (l : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) =>
    auxiliary_decomposition_data_height_bound_specialization.level_set_pow p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (hgen l) (n * k)
  have hd : witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cc t 𝒜.D) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((g + 2) ^ 8 : ℕ) :=
    coeff_in_ideal_witt_vector_valuation_filtration_3 y hn hDs
  have ho : witt_vector_frobenius_coeff_map p n S (eval_split_vars_hom cS (witt_vec_fn j) (cof j)) * witt_vector_frobenius_coeff_map p n S
      (x (.inl (.inl none))) ^ (n * k) *
      witt_vector_frobenius_coeff_map p n S eta_to_nat ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((g + 2) ^ 3 : ℕ) :=
    mono (by linarith) (mul (mul (coefficients_realizable_as_mvpolynomials j _ (hb j).2.1.1) (house_pow_le_pow_house _)) witt_frobenius_in_filter)
  have h_mu_bound_2 : witt_vector_frobenius_coeff_map p n S (x (.inr (j, none))) ∈ auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((g + 2) ^ 3 : ℕ) := by
    rw [hw, map_mul]
    exact mono (by linarith) (mul witt_frobenius_in_filter (coefficients_realizable_as_mvpolynomials j _ ((hb j).2.2 none).1))
  have h_j_bound_2 : ∀ a b c : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2), witt_vector_frobenius_coeff_map p n S (x (.inl a)) *
      witt_vector_frobenius_coeff_map p n S (x (.inl b)) * witt_vector_frobenius_coeff_map p n S (x (.inl c)) ^ (n * k) ∈
        auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y ((g + 2) ^ 3 : ℕ) := fun a b c =>
    mono (by linarith) (mul (mul (hgen a) (hgen b)) (house_pow_le_pow_house c))
  have hxb : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (localized_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (.inr (j, .inr 0))) =
      witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inr 0)))) :=
    eval_ghost_component hn x _
  refine ⟨P, Q, symplectic_period_result, poly_weight_monotone hP1 rk, poly_weight_monotone h_q_plus_one_bound rk, ?_, ?_⟩
  · rw [cross_product_proportionality]
    refine add_mem (Submodule.mem_sup_left
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
      (mono cube_bound_k ho))) (Submodule.mem_sup_right (Submodule.sum_mem _ fun f _ =>
        Submodule.mul_mem_mul (hπ f) ?_))
    have h1 := mul (mul (mul ho (h_j_bound_2 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2)))
        (.inr (j, .inl (f, 1)))))
      hd) (boolean_component_weight f)
    simp only [mul_assoc] at h1 ⊢
    exact mono (by linarith) h1
  · rw [map_sub, map_mul, hxb, graded_eigenvector_fixed]
    refine neg_mem (Submodule.sum_mem _ fun f _ => Submodule.mul_mem_mul (hπ f) ?_)
    have h2 := h_j_bound_2 (.inr (j, .inr 1)) (.inr (j, .inl (f, 2))) (.inr (j, .inl (f, 1)))
    have h3 := h_j_bound_2 (.inr (j, .inr 0)) (.inr (j, .inl (f, 3))) (.inr (j, .inl (f, 0)))
    have h4 := mul (mul (mul (hgen (.inr (j, .inr 0))) h_mu_bound_2) (hgen (.inr (j, .inl (f, 2)))))
      (house_pow_le_pow_house (.inr (j, .inl (f, 1))))
    have h5 : witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inr 1)))) * witt_vector_frobenius_coeff_map p n S
        (x (.inl (.inr (j, .inl (f, 2))))) *
        witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) -
        witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inr 0)))) * witt_vector_frobenius_coeff_map p n S
            (x (.inl (.inr (j, .inl (f, 3))))) *
          witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) -
        witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inr 0)))) * witt_vector_frobenius_coeff_map p n S (x (.inr (j, none))) *
          witt_vector_frobenius_coeff_map p n S (x (.inl (.inr (j, .inl (f, 2))))) * witt_vector_frobenius_coeff_map p n S
              (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) ∈
        auxiliary_decomposition_data_height_bound_specialization.witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n y (2 * ((g + 2) ^ 3 : ℕ)) :=
      sub_mem (sub_mem (mono (by linarith) h2) (mono (by linarith) h3)) (mono (by linarith) h4)
    exact mono (by linarith) (mul (mul hd (boolean_component_weight f)) h5)

end bounded_height_framework.witt_vector_valuation_filtration
