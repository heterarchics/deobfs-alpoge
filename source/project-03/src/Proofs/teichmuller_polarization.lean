import Proofs.integral_lattice_valuation
import Proofs.antisymmetric_bilinear_lattice
import Proofs.lattice_norm_geometry
import Proofs.gauss_sum_quadratic_forms
import Proofs.theta_function_lattice
import Proofs.theta_function_lattice_4

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K vanishing_ideal_cone_geometry Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}
namespace polarization_lattice_membership

section
open MvPolynomial antisymmetric_bilinear_lattice

theorem field_predicate_transfer {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : pair_of_rational_vectors (Fin g) → k} (h : theta_function_axiomatization r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : theta_non_degenerate r θ) : weighted_homogeneous_polynomial_law_theta_function_analytic_lattice r (theta_term_vanishing_ideal_cone_geometry (r ^ 2) e θ) := by
  have poly_f : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 poly_f
  have h_theta_vanishing_2 : ∀ a (b : connected_decomposition_group_action (Fin g) (r ^ 2)), theta_term_vanishing_ideal_cone_geometry (r ^ 2) e θ a b = T e θ (r ^ 2 • a) (scaled_rational_vector_pair b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have monomial_weight : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have term_neg_x : ∀ b : connected_decomposition_group_action (Fin g) (r ^ 2), -scaled_rational_vector_pair (-b) - scaled_rational_vector_pair b ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g) := fun b => by
    choose f hf using monomial_weight
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact membership_via_pair_embedding.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => T_lattice_shift_proportional h (term_neg_x b)
  have infinite_place_nat_eq_id : ∀ a (b : connected_decomposition_group_action (Fin g) (r ^ 2)), T e θ (-(r ^ 2 • a)) (scaled_rational_vector_pair b) =
      u (-b) * theta_term_vanishing_ideal_cone_geometry (r ^ 2) e θ a (-b) := fun a b => by
    rw [h_theta_vanishing_2, ← hu, neg_neg, ← T_neg_symmetry h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have int_to_zmod_reduction : ∀ B : pair_of_rational_vectors (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := membership_via_pair_embedding.1 (r_squared_smul_in_lattice exponential_size_bound)
    obtain ⟨i, h1, -⟩ := decompose_modular_element m0 hz
    obtain ⟨v, -, boolean_component_weight⟩ := T_lattice_shift_proportional h h1
    have := boolean_component_weight (r ^ 2 • a)
    rw [← h_theta_vanishing_2, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (e_ne_zero_x h _) product_le_exponential this
  · obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := hs (scaled_rational_vector_pair i - scaled_rational_vector_pair j + ∑ s, scaled_rational_vector_pair (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → pair_of_rational_vectors (Fin g) := Function.update (fun _ => c) o (scaled_rational_vector_pair i - scaled_rational_vector_pair j + ∑ s, scaled_rational_vector_pair (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using product_le_exponential
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := main_product_sum_identity_antisymmetric_bilinear_lattice h poly_f h₀ cd
      (Sum.elim (fun _ => scaled_rational_vector_pair j) (Sum.elim (fun _ => -scaled_rational_vector_pair i) (Sum.elim γ fun s => -scaled_rational_vector_pair (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact smul_representative_mem m0 j
        · exact smul_neg (r ^ 2) (scaled_rational_vector_pair i) ▸ neg_mem (smul_representative_mem m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (smul_representative_mem m0 i) (smul_representative_mem m0 j))
              (sum_mem fun s _ => smul_representative_mem m0 _)) (r_squared_smul_in_lattice exponential_size_bound)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact r_squared_smul_in_lattice c1
        · exact smul_neg (r ^ 2) (scaled_rational_vector_pair (l s)) ▸ neg_mem (smul_representative_mem m0 _))
      (by
        convert add_mem exponential_size_bound (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (scaled_rational_vector_pair (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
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
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, T_neg_symmetry h,
        Pi.zero_apply, T_zero_left h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, infinite_place_nat_eq_id, ← h_theta_vanishing_2] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

open approximation_hypotheses_valuation_definitions

theorem evaluation_identity_theta_term (m : ℕ) (a : pair_of_rational_vectors (Fin g)) :
    theta_term_vanishing_ideal_cone_geometry m (fun t => ex t) (fun a => gaussian_lattice_product Ω (replace_form a)) a = one_point_coords m Ω (replace_form a) := by
  funext b
  simp only [theta_term_vanishing_ideal_cone_geometry, ring_automorphism_lifting.K.one_point_coords, alg_ev_map]
  congr 2
  · simp [alternating_dot_product, sym, scaled_rational_vector_pair, scaled_base_point, replace_form, dotProduct]
  · ext <;> simp [replace_form, scaled_rational_vector_pair, scaled_base_point]

theorem mem_implies_exists_l {a : V (Fin g)} : a ∈ polarization_lattice g ↔ ∃ l, a = energy_vector l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, zero_eq_zero_theta_exponential_symmetry.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (embed_additive_theta_exponential_symmetry l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [energy_vector]⟩

theorem inj (h : symmetric_positive_definite_imaginary Ω) {a a' : V (Fin g)} {c : ℂ} (k : one_point_coords 4 Ω a = c • one_point_coords 4 Ω a') :
    ∃ l, a = a' + energy_vector l := by
  have k₁ : ∀ x, alg_ev_map 1 ((4 : ℝ)⁻¹ • energy_vector x) (gaussian_lattice_product Ω) ((4 : ℝ) • a) =
      c * alg_ev_map 1 ((4 : ℝ)⁻¹ • energy_vector x) (gaussian_lattice_product Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := lift_to_residue_field (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show approximation_hypotheses_valuation_definitions.up (0 : connected_decomposition_group_action (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := gaussian_shift_composition 1 (scaled_base_point r) (energy_vector l) (gaussian_lattice_product Ω)
    rw [h.gaussian_shift_on_base, smul_compat_theta_exponential_symmetry, show scaled_base_point r + energy_vector l = (4 : ℝ)⁻¹ • energy_vector x by
      rw [hl, embed_additive_theta_exponential_symmetry, embed_int_smul, smul_add, Int.cast_natCast, eq_scaled_up]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have eval_rename_sum_inr_eq_aeval_map : alg_ev_map 1 (scaled_base_point r) (gaussian_lattice_product Ω) ((4 : ℝ) • a) = c * alg_ev_map 1 (scaled_base_point r) (gaussian_lattice_product Ω) ((4 : ℝ) • a') := congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (ex_never_zero_periodic_function_fourier _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, eval_rename_sum_inr_eq_aeval_map, mul_left_comm]
  have k₂ : ∀ x a i, one_point_coords 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • energy_vector x) i =
      ex (sym (scaled_base_point i) ((4 : ℝ)⁻¹ • energy_vector x) : ℝ) * ex (-sym (energy_vector x) a : ℝ) *
        alg_ev_map 1 ((4 : ℝ)⁻¹ • energy_vector (x + (2 : ℤ) • approximation_hypotheses_valuation_definitions.up i)) (gaussian_lattice_product Ω) ((4 : ℝ) • a) := fun x a i => by
    rw [ring_automorphism_lifting.K.one_point_coords, alg_ev_map, alg_ev_map, eq_scaled_up, embed_additive_theta_exponential_symmetry, embed_int_smul, ← mul_assoc, ← ex_add_periodic_function_fourier, ← ex_add_periodic_function_fourier]
    congr 2
    · simp only [smul_add, smul_smul, sym_add_left_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, ex (sym (energy_vector x) a : ℝ) • one_point_coords 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • energy_vector x) =
      (c * ex (sym (energy_vector x) a' : ℝ)) • one_point_coords 2 Ω ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • energy_vector x) := fun x => by
    have z : ∀ t : ℝ, ex t * ex (-t : ℝ) = 1 := fun t => by rw [← ex_add_periodic_function_fourier]; simp [ex_zero]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (ex (sym (scaled_base_point i) ((4 : ℝ)⁻¹ • energy_vector x) : ℝ) * c *
      alg_ev_map 1 ((4 : ℝ)⁻¹ • energy_vector (x + (2 : ℤ) • approximation_hypotheses_valuation_definitions.up i)) (gaussian_lattice_product Ω) ((4 : ℝ) • a')) *
        (z (sym (energy_vector x) a) - z (sym (energy_vector x) a'))
  obtain ⟨l, hl⟩ := h.theta_level2_proportional_lattice ((eq_inv_smul_iff₀ (ex_never_zero_periodic_function_fourier _)).2 (k₃ 0) |>.trans (smul_smul _ _ _))
  rw [zero_eq_zero_theta_exponential_symmetry, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • energy_vector l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, ex (sym (energy_vector x) a' : ℝ) * ex (8 * sym a' (energy_vector l) : ℝ) *
      ex (sym (energy_vector x) (energy_vector l) : ℝ) = c * ex (sym (energy_vector x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.gaussian_even_power_shift even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.even_index_theta_nonzero even_two two_ne_zero _) this)
    simp only [← ex_add_periodic_function_fourier, sym_add_left_theta_exponential_symmetry, sym_add_right_theta_exponential_symmetry, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
    congr 1
    push_cast
    ring
  have h5_witness : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [zero_eq_zero_theta_exponential_symmetry, show ∀ y : V (Fin g), sym 0 y = 0 by simp [sym], Complex.ofReal_zero, ex_zero,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (ex _), mul_eq_left₀ (mul_ne_zero (ex_never_zero_periodic_function_fourier _) (ex_never_zero_periodic_function_fourier _))] at e1
    obtain ⟨z, hz⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (r := sym (energy_vector x) (energy_vector l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [sym_of_embed_pair_formula, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => h5_witness (0, -Pi.single i 1)
  choose q hq using fun i => h5_witness (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [energy_vector, hp, hq]

end polarization_lattice_membership

open polarization_lattice_membership

theorem teichmuller_lift_degree_bound (h : symmetric_positive_definite_imaginary Ω) : weighted_homogeneous_polynomial_law_theta_function_analytic_lattice 2 (one_point_coords 4 Ω) := by
  refine ⟨h.even_index_theta_nonzero (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ := (field_predicate_transfer (linear_form_preservation h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.even_index_theta_nonzero even_two two_ne_zero (replace_form ((2 : ℚ)⁻¹ • a)))
    rw [← evaluation_identity_theta_term, theta_term_vanishing_ideal_cone_geometry, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, antisymmetric_bilinear_lattice.smul_representative_mem two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => one_point_coords 4 Ω a b := fun b =>
    (h.gaussians_is_gaussian.alg_ev_map h _).continuous_2.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (rational_points_dense_complex_exponential_fundamentals.prod rational_points_dense_complex_exponential_fundamentals).induction (P := fun x : V _ × V _ =>
    MvPolynomial.eval (Sum.elim (one_point_coords 4 Ω x.1) (one_point_coords 4 Ω x.2)) P =
      one_point_coords 4 Ω (x.1 + x.2) i * one_point_coords 4 Ω (x.1 - x.2) i' * ∏ t, one_point_coords 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation hx
    obtain ⟨y, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation hy
    have := p2 x y
    simp only [evaluation_identity_theta_term] at this
    rwa [show replace_form (x + y) = replace_form x + replace_form y by ext <;> simp [replace_form],
      show replace_form (x - y) = replace_form x - replace_form y by ext <;> simp [replace_form]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem exists_perfect_closure_with_property (h : symmetric_positive_definite_imaginary Ω) : ∃ Λ, (∀ a, affine_transform Ω a ∈ Λ ↔ a ∈ polarization_lattice g) ∧
    T_analytic_structure (RingHom.id ℂ) Λ (discrete_gaussian_lattice 4 Ω) := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := compact_fundamental_domain_vanishing_ideal_cone_geometry (n := Fin g)
  have relation_monotone_zero_level : ∀ m, Differentiable ℂ (discrete_gaussian_lattice m Ω) := fun m => differentiableOn_univ.1
    (analytic_on_mth_order_derivative (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (polarization_lattice g).map (P : V (Fin g) →+ Fin g → ℂ) ↔ a ∈ polarization_lattice g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : V (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, relation_monotone_zero_level 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, ceiling_quotient_formula.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, gaussian_moment_identity h]
    exact smul_ne_zero (inv_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals _)) (h.even_index_theta_nonzero (by decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, mem_implies_exists_l, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := inj h (a := a) (a' := b) (by
        rw [h.gaussian_power_formula, k, gaussian_moment_identity h, smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, gaussian_moment_identity h, h.gaussian_even_power_shift (by decide), h.gaussian_power_formula, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) 4 := fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, scaled_base_point (D b) = scaled_base_point b := fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, discrete_gaussian_lattice 2 Ω ((2 : ℂ) • z) = fun b => discrete_gaussian_lattice 4 Ω z (D b) := fun z => funext fun b => by
      simp only [discrete_gaussian_lattice, e1, smul_smul]
      norm_num
    have d1 := ((relation_monotone_zero_level 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (relation_monotone_zero_level 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => discrete_gaussian_lattice 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.level2_theta_derivative_injective (z := (2 : ℂ) • z) (t := (2 : ℂ) • t) (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := degree_formula_local_embedding_approximation a
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← map_sub, mem, add_sub_cancel_left]; exact mem_implies_exists_l.2 ⟨l, rfl⟩⟩

end group_action_lifting.T
