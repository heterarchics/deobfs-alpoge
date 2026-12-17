import Proofs.schh_method_bound
import Proofs.height_bound_quadratic_forms_4
import Proofs.tower_degree_vanishing
import Proofs.height_quadratic_forms
import Proofs.theta_two_modular
import Proofs.theta_series_deformation

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K schmidt_evertse_ferretti_toolkit homogeneous_vanishing_height MvPolynomial Height Module Function Set

variable {g N c k r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F Λ : Type} [Field F] [NumberField F] {i : F →+* ℂ}
  {t : Λ → V (Fin g)} {x : Λ → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → F} {μ : ℝ} {f : Option (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N}

theorem even_nonzero_implies_property (N₀ : N ≠ 0) (hN : Even N) : theta_determinant_nonvanishing g N := fun Ω h a z => by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : m ≠ 0 := right_ne_zero_of_mul N₀
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  let s (u : Fin 2) : Fin (2 * m) := ⟨u * m, Nat.mul_lt_mul_of_pos_right u.2 m₀.bot_lt⟩
  have e (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) : scaled_y0 (s ∘ b.1, s ∘ b.2) = scaled_y0 b := by ext <;> simp [scaled_y0, s, mul_div_mul_right _ _ m₁]
  refine property_holds_matrix_quadratic_forms g Ω h a (_root_.funext fun I => Eq.trans ?_ (congrFun z fun j => (s ∘ (I j).1, s ∘ (I j).2)))
  exact congrArg Matrix.det (Matrix.ext fun j l => by simp only [Matrix.submatrix_apply, extend_derivations_to_adjoin, Matrix.of_apply, e])

variable (N Ω f) in
def vertical_independent : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (evaluation_2 N Ω a ∘ f) Q = 0) → Q = 0

theorem existence_algebraic_independence (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0) (hN : Even N) : ∃ f, vertical_independent N Ω f :=
  free_extension_exists (p := evaluation_2 N Ω) (extend_derivations_to_adjoin N Ω) (injective_map_on_support h hN id) (fun n Q => main_theorem_39 g N n Ω Q h)
    fun a => ne_iff.1 (even_nonzero_implies_property N₀ hN Ω h a)

variable (N Ω t k) in
def dense_evaluation_property : Prop := ∀ (Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ) n, n ≤ k → Q.IsHomogeneous n →
  (∀ l, eval (evaluation_2 N Ω (t l)) Q = 0) → ∀ a, eval (evaluation_2 N Ω a) Q = 0

theorem dense_evaluation_property.spec_map_zero_factorization (dense : dense_evaluation_property N k Ω t) (hk : tower_exponent_bound_matrix_quadratic_forms g N ≤ k) (h : symmetric_positive_definite_imaginary Ω) (N₀ : N ≠ 0)
    (hN : Even N) (free : vertical_independent N Ω f) (hx : ∀ l, residue_pair_def i (x l) (evaluation_2 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) : ∃ ρ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → (Fin (tower_exponent_bound_matrix_quadratic_forms g N) → Option (Option (Fin g))) → F,
      logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ tower_degree_bound_matrix_quadratic_forms g N * (μ + finrank ℚ F) ∧ ∀ b ∉ range f,
        (∀ a, eval (evaluation_2 N Ω a) (map i (expand_via_dual f b (ρ b))) = 0) ∧
          ∃ a, eval (evaluation_2 N Ω a) (pderiv b (map i (expand_via_dual f b (ρ b)))) ≠ 0 := by
  obtain ⟨E, hE⟩ : ∃ E : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → Option (Option (Fin g)) → _, E = fun b o => o.elim b f := ⟨_, rfl⟩
  choose Q Q₀ hQ ratio_le_sum_cross using fun b => zmodq_module_extension h hN N₀ (E b)
  rw [tower_degree_bound_matrix_quadratic_forms]
  generalize tower_exponent_bound_matrix_quadratic_forms g N = d at *
  choose R hR hw hs using fun b =>
    homogeneous_vanishing_with_nonzero_derivative (injective_map_on_support h hN (E b)) none (by subst hE; exact free) _ (Q b) (Q₀ b) (hQ b) (ratio_le_sum_cross b)
  choose ρ product_triple_le rho_eq_s_on_G2 h_rho_properties h_rho_property using fun b => auxiliary_height_bound_with_nonvanishing_derivative i (q := fun a => evaluation_2 N Ω a ∘ E b) (t := t)
    (x := fun l => x l ∘ E b) μ₀ (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ E b) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (low l)) (fun u hu a => by
      have := dense _ _ hk (is_homogeneous_of_construction (f := f) b u)
      simp only [expand_via_dual, map_sum, map_mul, map_prod, eval_C, eval_X] at this
      subst hE
      exact this hu a) (hR b) (hw b) (hs b)
  subst hE
  refine ⟨ρ, ((log_height_flattened_product_bound ρ h_rho_properties).trans (Finset.sum_le_sum fun b _ => h_rho_property b)).trans ?_, fun b hb => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_pow]
    generalize (g + 2) ^ d = n
    generalize N ^ g * N ^ g = s
    push_cast
    nlinarith [show (0 : ℝ) ≤ s * n * (n * μ + d * finrank ℚ F) by positivity,
      show (0 : ℝ) ≤ d * (μ + finrank ℚ F) by positivity]
  · have e : map i (expand_via_dual f b (ρ b)) =
        rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [expand_via_dual, map_sum, map_mul, map_prod, rename_C, rename_X, map_C, map_X]
    simp only [e, eval_rename, pderiv_rename_commute_homogeneous_vanishing_height_2 hb]
    exact ⟨product_triple_le b, rho_eq_s_on_G2 b⟩

theorem dense_evaluation_property.generic_fiber (dense : dense_evaluation_property N k Ω t) (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (free : vertical_independent N Ω f)
    (hx : ∀ l, residue_pair_def i (x l) (evaluation_2 N Ω (t l))) {D : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) F} {d T : ℕ}
    (hD : D.IsHomogeneous d) (D₀ : ∃ a, eval (evaluation_2 N Ω a) (map i D) ≠ 0) (hk : T + d ≤ k) :
    schmidt_evertse_ferretti_toolkit.strong_nondegeneracy r T f {y | y ∈ range x ∧ eval y D ≠ 0} := fun S hS hH => by
  by_contra! all
  choose! w hw using fun H m => (hH H m).2
  refine Finset.prod_ne_zero_iff.2 (fun H m => (hH H m).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine weighted_homogeneous_schmidt_evertse_ferretti_toolkit.homogeneous_vanishing_transfer_schmidt_evertse_ferretti_toolkit_2 (S := (· ∘ f) '' {y | y ∈ range x ∧ eval y D ≠ 0}) (T := univ)
    (fun Q n hn hQ z y _ => ?_) ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd S _).trans hS)
    (fun u hu => ?_) (fun j l => y (j, l)) fun _ => mem_univ _
  · have hom := hQ.rename_isHomogeneous (f := f)
    rw [map_injective i i.injective ((free _ n (hQ.map i) fun a => by_contra fun ne => ?_).trans (map_zero _).symm),
      map_zero]
    obtain ⟨a, ha⟩ := homogeneous_poly_theta_product_nonvanishing h hN id (hom.map i) (hD.map i)
      ⟨a, by rwa [map_rename, eval_rename]⟩ D₀
    refine ha (dense _ _ (by omega) ((hom.map i).mul (hD.map i)) (fun l => ?_) a)
    rw [← map_mul, (hx l).eval_zero_iff_homogeneous (hom.mul hD), map_mul, eval_rename]
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => z _ ⟨_, ⟨⟨l, rfl⟩, ne⟩, rfl⟩)
  · choose y hy e using hu
    obtain ⟨H, m, z⟩ := all y hy
    rw [map_prod]
    exact Finset.prod_eq_zero m (by simpa only [← e, comp_apply] using z)

def auxiliary_natural_number_bound (g N r : ℕ) : ℕ := base_count_bound (tower_degree_bound_matrix_quadratic_forms g N) g N + r * N ^ (2 * g) + r + tower_degree_bound_matrix_quadratic_forms g N + 1

def extended_bound_e_g_n_r (e : ℕ → ℕ) (g N r : ℕ) : ℕ := bound e (auxiliary_natural_number_bound g N r) + (N ^ (2 * g) + 1) * tower_exponent_bound_matrix_quadratic_forms g N

def coefficient_bound_g_n (g N : ℕ) : ℕ := (base_count_bound (tower_degree_bound_matrix_quadratic_forms g N) g N + 1) * tower_degree_bound_matrix_quadratic_forms g N + 1

theorem dense_evaluation_property.main_height_inequality_matrix_quadratic_forms_3 {e : ℕ → ℕ} {s : ℕ → ℝ} {τ : ℝ} (dense : dense_evaluation_property N (extended_bound_e_g_n_r e g N r) Ω t)
    (gauss_norm : schh_method_hypothesis F e s) (hτ : ∀ m < bound e (auxiliary_natural_number_bound g N r), s m ≤ τ) (modified_energy_functional : height_inequality_property_matrix_quadratic_forms g N c) (h : symmetric_positive_definite_imaginary Ω)
    (N₀ : N ≠ 0) (hN : Even N) (hx : ∀ l, residue_pair_def i (x l) (evaluation_2 N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → F} (hy : residue_pair_def i y (evaluate_quadratic_form N Ω)) :
    r * (logHeight y - c * finrank ℚ F) ≤ coefficient_bound_g_n g N * (μ + finrank ℚ F) + τ := by
  classical
  obtain ⟨f, free⟩ := existence_algebraic_independence h N₀ hN
  obtain ⟨ρ, hz, hρ⟩ := dense.spec_map_zero_factorization (le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) h N₀ hN free
    hx μ₀ low
  have hk : tower_exponent_bound_matrix_quadratic_forms g N ≤ tower_degree_bound_matrix_quadratic_forms g N := Nat.le_add_left _ _
  rw [extended_bound_e_g_n_r] at dense
  generalize tower_exponent_bound_matrix_quadratic_forms g N = d at ρ hz hρ hk dense
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have morphism_evaluation_at_points : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ base_count_bound (tower_degree_bound_matrix_quadratic_forms g N) g N := by
    rw [Fintype.card_prod, card_eq_ncard_of_weighted_sum, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have hom (b) := is_homogeneous_of_construction (f := f) b (ρ b)
  have main := schh_method_main_bound (n := auxiliary_natural_number_bound g N r) (r := r) (R := computable_pred_degree_bounded d f) (z := fun s : _ × _ => ρ s.1 s.2)
    (η := logHeight y - c * finrank ℚ F) gauss_norm inj (by rw [card_eq_ncard_of_weighted_sum, auxiliary_natural_number_bound]; omega) (by rw [auxiliary_natural_number_bound]; omega)
    (fun b _ => is_left_of_degree_bound (by rw [auxiliary_natural_number_bound]; omega) b) μ₀ (by
      rintro _ ⟨⟨l, rfl⟩, ne⟩
      rw [map_prod, Finset.prod_ne_zero_iff] at ne
      have z (b) (hb : b ∉ range f) := And.intro (((hx l).eval_zero_iff_homogeneous (hom b)).1 ((hρ b hb).1 _))
        (ne ⟨b, hb⟩ (Finset.mem_univ _))
      simp only [eval_map_eq_apply]
      refine ⟨vandermonde_nonvanishing z, low l, fun v ratio_le_sum_cross => ?_⟩
      obtain ⟨κ, hκ, q⟩ := hx l
      have := determinant_scaling_identity_schmidt_evertse_ferretti_toolkit i hκ z ratio_le_sum_cross (extend_derivations_to_adjoin N Ω (t l)) fun b hb j => by
        rw [← q, ← ring_hom_map_construction]
        exact main_theorem_39 g N d Ω _ h ((hom b).map i) (hρ b hb).1 _ j
      have := modified_energy_functional F i Ω (t l) y _ _ h hy (hx l)
        ⟨_, fun o => even_nonzero_implies_property N₀ hN Ω h (t l) (this.trans (by rw [o, zero_smul])), this⟩
      rw [Fintype.card_option, Fintype.card_fin]
      push_cast
      linarith)
    (dense.generic_fiber h hN free hx (IsHomogeneous.prod Finset.univ (fun b : {b // b ∉ range f} =>
      pderiv b.1 (expand_via_dual f b.1 (ρ b))) _ fun b _ => (hom b).pderiv)
      ((injective_map_on_support h hN id {b // b ∉ range f} _ fun b => ⟨⟨_, ((hom b).map i).pderiv⟩, (hρ b b.2).2⟩).imp
        fun a ha => by simpa only [map_prod, Finset.prod_ne_zero_iff, ← pderiv_map, comp_id] using fun b _ => ha b) (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← card_eq_ncard_of_weighted_sum]
      exact add_le_add_right (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans le_self_add) (Nat.sub_le _ _)) _)) hτ
  have := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 morphism_evaluation_at_points) 1) hz (logHeight_nonneg _) (by positivity)
  rw [coefficient_bound_g_n]
  push_cast
  linarith [show (0 : ℝ) ≤ finrank ℚ F by positivity]

end matrix_quadratic_forms_2
