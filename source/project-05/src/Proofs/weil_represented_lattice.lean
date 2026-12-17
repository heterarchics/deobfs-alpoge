import Proofs.lattice_theta_automorphy
import Proofs.scheme_section_compatibility
import Proofs.lattice_gaussian_sum_bounds
import Proofs.gaussian_sum_identities

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.differentiable_lattice_structure

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {w : B.X ⟶ B.X}
  {j : phase_space_pair (Fin g) →+ additive_monoid_hom_to_obj B (e.comp (algebraMap M alg_closure_Q))} {σ : RingAut ℂ}
section
section
open MvPolynomial

theorem rank_r_squared_property {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : rational_pair_type (Fin g) →
    k} (h : weil_representation_structure r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : theta_nonvanishing_gaussian_sum_identities r θ) :
      weighted_homogeneous_polynomial_law_differentiable_lattice_structure r (weil_summand (r ^ 2) e θ) := by
  have poly_f : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 poly_f
  have h_theta_vanishing_3 : ∀ a (b : pair_of_fin_functions (Fin g) (r ^ 2)), weil_summand (r ^ 2) e θ a b = gauss_sum_factor e θ
    (r ^ 2 • a) (scale_lattice_point_rat b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have monomial_weight : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have term_neg_x : ∀ b : pair_of_fin_functions (Fin g) (r ^ 2),
    -scale_lattice_point_rat (-b) - scale_lattice_point_rat b ∈ integer_lattice_subgroup (Fin g) := fun b => by
    choose f hf using monomial_weight
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact mem_lattice_iff_mk.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => gauss_sum_factor_equiv_up_to_scalar h (term_neg_x b)
  have infinite_place_nat_eq_id : ∀ a (b : pair_of_fin_functions (Fin g) (r ^ 2)),
    gauss_sum_factor e θ (-(r ^ 2 • a)) (scale_lattice_point_rat b) =
      u (-b) * weil_summand (r ^ 2) e θ a (-b) := fun a b => by
    rw [h_theta_vanishing_3, ← hu, neg_neg, ← gauss_sum_factor_neg h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have int_to_zmod_reduction : ∀ B : rational_pair_type (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := mem_lattice_iff_mk.1 (r_sq_smul_mem_sublattice exponential_size_bound)
    obtain ⟨i, h1, -⟩ := exists_mod_reduction m0 hz
    obtain ⟨v, -, boolean_component_weight⟩ := gauss_sum_factor_equiv_up_to_scalar h h1
    have := boolean_component_weight (r ^ 2 • a)
    rw [← h_theta_vanishing_3, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (e_never_zero_gaussian_sum_identities_2 h _) product_le_exponential this
  · obtain ⟨b, exponential_size_bound, product_le_exponential⟩ :=
      hs (scale_lattice_point_rat i - scale_lattice_point_rat j + ∑ s, scale_lattice_point_rat (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → rational_pair_type (Fin g) :=
      Function.update (fun _ => c) o (scale_lattice_point_rat i - scale_lattice_point_rat j + ∑ s,
      scale_lattice_point_rat (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using product_le_exponential
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := gauss_sum_decomposition_gaussian_sum_identities h poly_f h₀ cd
      (Sum.elim (fun _ => scale_lattice_point_rat j) (Sum.elim (fun _ =>
        -scale_lattice_point_rat i) (Sum.elim γ fun s => -scale_lattice_point_rat (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact scalar_mul_mem_sublattice m0 j
        · exact smul_neg (r ^ 2) (scale_lattice_point_rat i) ▸ neg_mem
            (scalar_mul_mem_sublattice m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (scalar_mul_mem_sublattice m0 i)
              (scalar_mul_mem_sublattice m0 j))
              (sum_mem fun s _ => scalar_mul_mem_sublattice m0 _))
                (r_sq_smul_mem_sublattice exponential_size_bound)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact r_sq_smul_mem_sublattice c1
        · exact smul_neg (r ^ 2) (scale_lattice_point_rat (l s)) ▸ neg_mem
            (scalar_mul_mem_sublattice m0 _))
      (by
        convert add_mem exponential_size_bound (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (scale_lattice_point_rat (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, int_to_zmod_reduction]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
        gauss_sum_factor_neg h,
        Pi.zero_apply, gauss_sum_factor_zero_left h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, infinite_place_nat_eq_id, ← h_theta_vanishing_3] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

theorem eval_simplify_m (m : ℕ) (a : rational_pair_type (Fin g)) :
    weil_summand m (fun t => complex_exponential_factor t) (fun a =>
      gauss_sum_shifted Ω (cast_rat_to_real_pair a)) a = gauss_sum_eval_scaled m Ω (cast_rat_to_real_pair a) := by
  funext b
  simp only [weil_summand, gauss_sum_eval_scaled, gauss_kernel_twist]
  congr 2
  · simp [rational_symplectic_form, symplectic_form_gaussian_sum_identities, scale_lattice_point_rat, scale_lattice_point, cast_rat_to_real_pair,
      dotProduct]
  · ext <;> simp [cast_rat_to_real_pair, scale_lattice_point_rat, scale_lattice_point]

theorem membership_iff_l_exists {a : phase_space_pair (Fin g)} :
    a ∈ lattice_subgroup_generated_by_integer_cast g ↔ ∃ l, a = cast_integer_to_real_pair l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, embedding_of_zero_is_zero.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (lattice_map_additive_gaussian_sum_identities l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [cast_integer_to_real_pair]⟩

private theorem scalar_mult_implies_translation (h : valid_kahler_potential Ω)
    {a a' : phase_space_pair (Fin g)} {c : ℂ} (k : gauss_sum_eval_scaled 4 Ω a = c • gauss_sum_eval_scaled 4 Ω a') :
    ∃ l, a = a' + cast_integer_to_real_pair l := by
  have k₁ : ∀ x, gauss_kernel_twist 1 ((4 : ℝ)⁻¹ • cast_integer_to_real_pair x) (gauss_sum_shifted Ω) ((4 : ℝ) • a) =
      c * gauss_kernel_twist 1 ((4 : ℝ)⁻¹ • cast_integer_to_real_pair x) (gauss_sum_shifted Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := shift_decomposition_mod_m (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := gaussian_integral_composition 1 (scale_lattice_point r) (cast_integer_to_real_pair l) (gauss_sum_shifted Ω)
    rw [h.theta_shift_sign, translation_smul_compat,
      show scale_lattice_point r + cast_integer_to_real_pair l = (4 : ℝ)⁻¹ • cast_integer_to_real_pair x by
      rw [hl, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, smul_add, Int.cast_natCast,
        canonical_rep_formula]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have eval_rename_sum_inr_eq_aeval_map : gauss_kernel_twist 1 (scale_lattice_point r) (gauss_sum_shifted Ω)
      ((4 : ℝ) • a) = c * gauss_kernel_twist 1 (scale_lattice_point r) (gauss_sum_shifted Ω) ((4 : ℝ) • a') :=
      congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (complex_exp_never_zero _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, eval_rename_sum_inr_eq_aeval_map, mul_left_comm]
  have k₂ : ∀ x a i, gauss_sum_eval_scaled 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • cast_integer_to_real_pair x) i =
      complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point i) ((4 : ℝ)⁻¹ • cast_integer_to_real_pair x) : ℝ) * complex_exponential_factor
        (-symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x) a : ℝ) *
        gauss_kernel_twist 1 ((4 : ℝ)⁻¹ • cast_integer_to_real_pair (x + (2 : ℤ) • pair_nat_to_int_cast i)) (gauss_sum_shifted Ω)
          ((4 : ℝ) • a) := fun x a i => by
    rw [gauss_sum_eval_scaled, gauss_kernel_twist, gauss_kernel_twist, canonical_rep_formula,
      lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, ← mul_assoc, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
    congr 2
    · simp only [smul_add, smul_smul, bilinear_add_left_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities,
        bilinear_smul_left, bilinear_smul_right]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, complex_exponential_factor (symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x) a : ℝ) • gauss_sum_eval_scaled 2 Ω
    ((2 : ℝ) • a + (8 : ℝ)⁻¹ • cast_integer_to_real_pair x) =
      (c * complex_exponential_factor (symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x) a' : ℝ)) • gauss_sum_eval_scaled 2 Ω
        ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • cast_integer_to_real_pair x) := fun x => by
    have z : ∀ t : ℝ, complex_exponential_factor t * complex_exponential_factor (-t : ℝ) = 1 :=
      fun t => by rw [← is_additive_to_multiplicative]; simp [complex_exp_zero]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point i)
      ((4 : ℝ)⁻¹ • cast_integer_to_real_pair x) : ℝ) * c *
      gauss_kernel_twist 1 ((4 : ℝ)⁻¹ • cast_integer_to_real_pair (x + (2 : ℤ) • pair_nat_to_int_cast i)) (gauss_sum_shifted Ω)
        ((4 : ℝ) • a')) *
        (z (symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x) a) - z (symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x) a'))
  obtain ⟨l, hl⟩ :=
    h.scalar_eq_implies_lattice_shift ((eq_inv_smul_iff₀ (complex_exp_never_zero _)).2 (k₃ 0) |>.trans
    (smul_smul _ _ _))
  rw [embedding_of_zero_is_zero, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • cast_integer_to_real_pair l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, complex_exponential_factor (symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x) a' : ℝ) * complex_exponential_factor (8 * symplectic_form_gaussian_sum_identities a'
    (cast_integer_to_real_pair l) : ℝ) *
      complex_exponential_factor (symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x) (cast_integer_to_real_pair l) : ℝ) = c * complex_exponential_factor
        (symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.gaussian_shift_even even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.even_degree_nonvanishing even_two two_ne_zero _) this)
    simp only [← is_additive_to_multiplicative, bilinear_add_left_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities,
      bilinear_smul_left, bilinear_smul_right]
    congr 1
    push_cast
    ring
  have h5_witness : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [embedding_of_zero_is_zero, show ∀ y : phase_space_pair (Fin g), symplectic_form_gaussian_sum_identities 0 y = 0 by
      simp [symplectic_form_gaussian_sum_identities], Complex.ofReal_zero, complex_exp_zero,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (complex_exponential_factor _),
      mul_eq_left₀ (mul_ne_zero (complex_exp_never_zero _) (complex_exp_never_zero _))] at e1
    obtain ⟨z, hz⟩ :=
      unit_character_implies_integer (r := symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair x)
      (cast_integer_to_real_pair l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [bilinear_on_lattice_components, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => h5_witness (0, -Pi.single i 1)
  choose q hq using fun i => h5_witness (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [cast_integer_to_real_pair, hp, hq]

end

theorem two_four (h : valid_kahler_potential Ω) :
    weighted_homogeneous_polynomial_law_differentiable_lattice_structure 2 (gauss_sum_eval_scaled 4 Ω) := by
  refine ⟨h.even_degree_nonvanishing (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ :=
    (rank_r_squared_property (theta_function_satisfies_condition h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.even_degree_nonvanishing even_two two_ne_zero (cast_rat_to_real_pair ((2 : ℚ)⁻¹ • a)))
    rw [← eval_simplify_m, weil_summand, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, scalar_mul_mem_sublattice two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => gauss_sum_eval_scaled 4 Ω a b := fun b =>
    (h.theta_analytic_one.gauss_kernel_twist h _).gaussian_integral_continuous.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (dense_nonvanishing_set.prod dense_nonvanishing_set).induction
    (P := fun x : phase_space_pair _ × phase_space_pair _ =>
    MvPolynomial.eval (Sum.elim (gauss_sum_eval_scaled 4 Ω x.1) (gauss_sum_eval_scaled 4 Ω x.2)) P =
      gauss_sum_eval_scaled 4 Ω (x.1 + x.2) i * gauss_sum_eval_scaled 4 Ω (x.1 - x.2) i' * ∏ t,
        gauss_sum_eval_scaled 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := surjectivity_onto_positive_definite hx
    obtain ⟨y, rfl⟩ := surjectivity_onto_positive_definite hy
    have := p2 x y
    simp only [eval_simplify_m] at this
    rwa [show cast_rat_to_real_pair (x + y) = cast_rat_to_real_pair x + cast_rat_to_real_pair y by ext <;> simp [cast_rat_to_real_pair],
      show cast_rat_to_real_pair (x - y) = cast_rat_to_real_pair x - cast_rat_to_real_pair y by
        ext <;> simp [cast_rat_to_real_pair]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem lattice_and_ring_hom_property (h : valid_kahler_potential Ω) :
    ∃ Λ, (∀ a, shifted_momentum Ω a ∈ Λ ↔ a ∈ lattice_subgroup_generated_by_integer_cast g) ∧
    theta_function_analyticity (RingHom.id ℂ) Λ (gauss_sum_full_term 4 Ω) := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := compact_fundamental_domain_gaussian_sum_identities (n := Fin g)
  have relation_monotone_zero_level : ∀ m, Differentiable ℂ (gauss_sum_full_term m Ω) := fun m => differentiableOn_univ.1
    (analytic_on_power_hermitian (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (lattice_subgroup_generated_by_integer_cast g).map (P : phase_space_pair (Fin g) →+ Fin g → ℂ) ↔
    a ∈ lattice_subgroup_generated_by_integer_cast g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : phase_space_pair (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, relation_monotone_zero_level 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, ceiling_quotient_formula.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, derivation_evaluation_formula_gaussian_sum_identities h]
    exact smul_ne_zero (inv_ne_zero (complex_exp_never_zero _)) (h.even_degree_nonvanishing (by
      decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, membership_iff_l_exists, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := scalar_mult_implies_translation h (a := a) (a' := b) (by
        rw [h.gaussian_expansion, k, derivation_evaluation_formula_gaussian_sum_identities h,
          smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, derivation_evaluation_formula_gaussian_sum_identities h,
        h.gaussian_shift_even   (by
          decide), h.gaussian_expansion, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : pair_of_fin_functions (Fin g) 2 → pair_of_fin_functions (Fin g) 4 :=
      fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, scale_lattice_point (D b) = scale_lattice_point b :=
      fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, gauss_sum_full_term 2 Ω ((2 : ℂ) • z) = fun b =>
      gauss_sum_full_term 4 Ω z (D b) := fun z => funext fun b => by
      simp only [gauss_sum_full_term, e1, smul_smul]
      norm_num
    have d1 := ((relation_monotone_zero_level 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul
      (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (relation_monotone_zero_level 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => gauss_sum_full_term 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.fderiv_proportionality_implies_zero_direction (z := (2 : ℂ) • z) (t := (2 : ℂ) • t)
      (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := degree_formula_local_embedding_approximation a
    exact ⟨_, ⟨x, hx, rfl⟩, by
      rw [← map_sub, mem, add_sub_cancel_left]; exact membership_iff_l_exists.2 ⟨l, rfl⟩⟩

end multivariate_polynomial_homogeneous.differentiable_lattice_structure

end

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.differentiable_lattice_structure

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {w : B.X ⟶ B.X}
  {j : phase_space_pair (Fin g) →+ additive_monoid_hom_to_obj B (e.comp (algebraMap M alg_closure_Q))} {σ : RingAut ℂ}

theorem rank_r_squared_property_field {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : rational_pair_type (Fin g) → k} (h : weil_representation_structure r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : theta_nonvanishing_gaussian_sum_identities r θ) :
      weighted_homogeneous_polynomial_law_differentiable_lattice_structure r (weil_summand (r ^ 2) E θ) := rank_r_squared_property h hr h₀ hs

end multivariate_polynomial_homogeneous.differentiable_lattice_structure

end
