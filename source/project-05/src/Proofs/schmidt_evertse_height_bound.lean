import Proofs.symplectic_phase_space
import Proofs.bounded_poly_finiteness_2

namespace schmidt_evertse_ferretti_toolkit

open elimination_height_bounds MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem update_preserves_vanishing [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : finite_dg_structure (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ}
      (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    finite_dg_structure (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, derivative_commutes_with_rename, ratio_mod_p, Finset.sum_eq_single s (fun t _ ht => by
      simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have inverse_in_a_prime : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => inverse_in_a_prime (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [inverse_in_a_prime])

private theorem auxiliary_height_bound_schmidt_evertse_ferretti_toolkit (h : growth_valuation_discriminant_bounds e C) (hf : Injective f) {P : Set (ι →
    F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, finite_dg_structure f (fun b => lead_from_matrix z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 f (fun b => lead_from_matrix z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (tangent_determinant v))
    {T : ℕ} (hd : hom_dense_approximation r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t →
      Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b)) → (∀ i ∉ A, choice_admissibility (fun _ => ()) n (G i)) →
      finite_dg_structure (Subtype.val : A → Z) G z → (borel_step e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : borel_step e n ≤ T := (iterate_bound_le_self e t _).trans hT
  have hs : n ≤ borel_step e n := iterate_bound_le_self e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ choice_admissibility transport_object (e n) H ∧
    lead_from_matrix (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, norm_nonneg_z⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := elimination_schmidt_evertse_ferretti_toolkit h0
      (by simpa using divisibility_preserved_under_rename (β' :=
        fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) norm_nonneg_z
    obtain ⟨G', h4, h5, s, reduction_coordinate_height_dichotomy⟩ := power_bound_with_derivative h1 h2 h3
    refine ih (borel_step e n) _ _ (by
      have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => val_at_mono_bound (hR b hb) hs) (fun i hi => ?_) (update_preserves_vanishing hz h5 reduction_coordinate_height_dichotomy) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact divisibility_preserved_under_rename (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (val_at_mono_bound h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact val_at_mono_bound (hG i (by simpa [his] using hi)) hs
  have h_free_eval : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := bounded_multivariate_polynomial_finite_set (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add h_free_eval (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn)
      (e n)
  obtain ⟨x, hx, kernel_nonzero⟩ :=
    hd ((S.filter fun H => H ≠ 0 ∧ choice_admissibility transport_object (e n) H).image (lead_from_matrix (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (total_degree_bound_schmidt_evertse_ferretti_toolkit _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, weighted_homogeneous_schmidt_evertse_ferretti_toolkit.lead_from_matrix _ this.2.1⟩)
  obtain ⟨H, h0, hH, norm_nonneg_z⟩ | ⟨v, boolean_component_weight, hI⟩ := main_dichotomy_schmidt_evertse_ferretti_toolkit h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd norm_nonneg_z (kernel_nonzero _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2,
      h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (tangent_determinant (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (boolean_component_weight j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ,
      mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have reduction_coordinate_height_dichotomy : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold borel_step; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 reduction_coordinate_height_dichotomy) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 h_free_eval) h3]

theorem main_height_inequality_schmidt_evertse_ferretti_toolkit (h : growth_valuation_discriminant_bounds e C) (hf : Injective f)
    (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, choice_admissibility Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, finite_dg_structure f (fun b => lead_from_matrix z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 f (fun b => lead_from_matrix z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (tangent_determinant v))
    (hd : hom_dense_approximation r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  auxiliary_height_bound_schmidt_evertse_ferretti_toolkit h hf hμ hP hd (n + 1) n Finset.univ 0
    (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end schmidt_evertse_ferretti_toolkit

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (rational_pair_type (Fin g)))

def is_modular_form_condition (q : ℕ) (F : phase_space_pair (Fin g) → ℂ) : Prop :=
  oscillatory_integrand_class Ω q F ∧ ∀ l ∈ L, gauss_kernel_twist q (cast_rat_to_real_pair l) F = F

noncomputable def embed_option_sigma (r : ℕ) (t : rational_pair_type (Fin g)) (a : phase_space_pair (Fin g)) : ℂ :=
  gauss_kernel_twist 1 (cast_rat_to_real_pair t) (gauss_sum_shifted Ω) ((r : ℝ) • a)

variable {L}

def row_op_closed_property (u : AddMonoid.End (rational_pair_type (Fin g) ⧸ L)) (n : ℕ) (a a' : rational_pair_type (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : rational_pair_type (Fin g)) = ((n : ℚ)⁻¹ • a' : rational_pair_type (Fin g))

def equivariant_function_pair_matrix_quadratic_forms (σ : RingAut ℂ) (u : AddMonoid.End (rational_pair_type (Fin g) ⧸ L))
    (F F' : phase_space_pair (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', row_op_closed_property u n a a' → σ (F (cast_rat_to_real_pair a)) = F' (cast_rat_to_real_pair a')

end

structure abelian_scheme_data (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (rational_pair_type (Fin g))
  action : Γ →* AddMonoid.End (rational_pair_type (Fin g) ⧸ lattice)
  symmetric_implies : valid_kahler_potential Ω
  ne_zero : k ≠ 0
  le : lattice ≤ integer_lattice_subgroup _
  exponent : ∀ l ∈ integer_lattice_subgroup _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', row_op_closed_property (action σ) n a a' → row_op_closed_property (action σ) n b b' →
    σ.1 (complex_exponential_factor (rational_symplectic_form a b : ℚ)) = complex_exponential_factor (rational_symplectic_form a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', is_modular_form_condition Ω lattice (r ^ 2) F ∧
    is_modular_form_condition Ω lattice (r ^ 2) F' ∧
    equivariant_function_pair_matrix_quadratic_forms σ.1 (action σ) F F'

namespace abelian_scheme_data

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : abelian_scheme_data g k Γ)

def greedy_fix : Set (rational_pair_type (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def nondegeneracy_condition_theta_series_lattice_action (r : ℕ) : Prop := ∀ F, is_modular_form_condition X.Ω X.lattice (r ^ 2) F →
  (∀ a : rational_pair_type (Fin g), (a : rational_pair_type (Fin g) ⧸ X.lattice) ∈ X.greedy_fix →
    F (cast_rat_to_real_pair a) = 0) → F = 0

structure special_projection_data (p : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    shifted_momentum X.Ω (cast_rat_to_real_pair (p a)) = N *ᵥ shifted_momentum X.Ω (cast_rat_to_real_pair a)
  adjoint : ∀ a b, rational_symplectic_form (p a) b = rational_symplectic_form a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  upper_range_set_is_closed : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end abelian_scheme_data

def bounded_torsion_existence_matrix_quadratic_forms_2 : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K),
  topological_krull_dim A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : abelian_scheme_data (8 * topological_krull_dim A) 1 Γ),
    Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : admissible_prime_spectrum A | IsOfFinAddOrder P ∧ ∀ s : intermediate_field_degree_as_set_function K,
      s • P = P}.encard ≤ X.greedy_fix.encard

def fixed_points_monotone_in_index_matrix_quadratic_forms_3 : Prop := ∀ g Γ (X : abelian_scheme_data g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : abelian_scheme_data (g * Γ.index) 1 ⊤, X.greedy_fix.encard ≤ Y.greedy_fix.encard

def computable_special_projection_existence : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : abelian_scheme_data g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.nondegeneracy_condition_theta_series_lattice_action r → ∃ p, X.special_projection_data p (H t).factorial ∧
    ∀ y ∈ X.greedy_fix, ∃ a, (H t).factorial • y = (p a : rational_pair_type (Fin g))

def dimension_reduction_property : Prop := ∀ g k c Γ (X : abelian_scheme_data g k Γ) p, c ≠ 0 → X.special_projection_data p c →
  ∃ g' < g, ∃ Y : abelian_scheme_data g' (k * k * c) Γ,
    {y ∈ X.greedy_fix | ∃ a, y = (p a : rational_pair_type (Fin g))}.encard ≤ Y.greedy_fix.encard

end matrix_quadratic_forms

end
