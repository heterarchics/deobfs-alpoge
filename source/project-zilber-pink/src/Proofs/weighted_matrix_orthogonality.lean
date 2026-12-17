import Proofs.galois_descent_valuation_6
import Proofs.hensel_lifting_deformation
import Proofs.p_adic_specialization_transfer
import Proofs.hensel_derivation_lift
import Proofs.bounded_lattice_approximation_2
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Finset data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Complex
open matrix_degree_bounded (Frame refined_local_solution_data Over multiplier_structure transpose_2 le_pow_base_bound)
open filtration_structure_module_map_teichmuller_2 (p_adic_data_structure lift_compatibility_condition weight_decomposition_data is_eisenstein_conjugate index_type_third_coproduct cell_lifting_data strict_weight_vanishing weight_condition_and_lattice_diff derivation_compatibility_condition_p_adic_valuation_galois_2)

variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}
section
variable {s : matrix_degree_bounded.CoefficientData} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
def h_lift_zmod (s : matrix_degree_bounded.CoefficientData) (E : Matrix (Fin s.N) (Fin D.n) ℂ) (y : vec_2 D.n ℝ) : sq_matrix s.N ℂ := ad s.L ℂ (E *ᵥ (I • unit_conjugate y))
theorem ad_injective_via_dot_product {u v : vec_2 s.N ℂ} (h : ∀ a b, (s.w a : ℕ) + s.w b = 2 → u a = 0 ∨ v b = 0) : u ⬝ᵥ transpose_relation s.L ℂ *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases c : (s.w a : ℕ) + s.w b = 2
  · rcases h a b c with z | z <;> simp [z]
  have : (s.L.c a * s.L.c b).trace = 0 := sum_eq_zero fun i _ => mul_apply.trans (sum_eq_zero fun j _ => by_contra fun z => by
    have := s.to_onnf_abbrev a j i (left_ne_zero_of_mul z)
    have := s.to_onnf_abbrev b i j (right_ne_zero_of_mul z)
    omega)
  simp [transpose_relation, this]
variable (F : Frame s y E)
include F
theorem surjectivity_alpha (v : vec_2 s.N ℂ) : ∃ z, E *ᵥ z = v :=
  (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (F.1.trans (by simp))).ge trivial
theorem lift_factorization_existence {A B : sq_matrix s.N ℂ} (h : A * E = B * E) : A = B := ext_of_mulVec_single fun i => by
  obtain ⟨z, e⟩ := surjectivity_alpha F (Pi.single i 1)
  rw [← e, mulVec_mulVec, h, mulVec_mulVec]
theorem e2_bv_invertibility (z : vec_2 D.n ℂ) : h_lift_zmod s E y *ᵥ E *ᵥ z = E *ᵥ ad D.L ℂ (I • unit_conjugate y) *ᵥ z := by rw [mulVec_mulVec, h_lift_zmod, ← F.2.1, mulVec_mulVec]
theorem row {a : Fin s.N} (h : s.w a = 0) (z : vec_2 D.n ℂ) : (E *ᵥ D.pm y *ᵥ z) a = (E *ᵥ z) a :=
  (dotProduct_mulVec (E a) _ z).trans (congrArg (· ⬝ᵥ z) ((F.2.2.2.2 a).2 h))
variable (hy : y ∈ D.X)
include hy
theorem low {a : Fin s.N} (h : s.w a = 0) (v : vec_2 s.N ℂ) : (h_lift_zmod s E y *ᵥ v) a = v a := by
  obtain ⟨z, rfl⟩ := surjectivity_alpha F v
  have : D.pm y * ad D.L ℂ (I • unit_conjugate y) = D.pm y := by
    rw [ad_smul_linear_bilinear_symplectic_bounds, pm, embed_right_real, smul_mul_assoc, sub_mul, smul_mul_smul_comm, I_mul_I, mul_smul_comm, ← pow_succ, ad_left_cubed_is_neg_self (bounded_lattice_approximation.mem_limit_set_implies_in_domain hy),
      ← pow_two, smul_neg, sub_neg_eq_add, neg_one_smul, neg_add_eq_sub]
  rw [e2_bv_invertibility F, ← row F h, mulVec_mulVec z, this, row F h]
theorem zero_weight_vanishing {Z : vec_2 s.N ℂ} (f : step_function_structure_entropy_decomposition_determinant s.w (ad s.L ℂ Z)) {a : Fin s.N} (h : s.w a = 0) : Z a = 0 := by
  rw [← low F hy h Z, h_lift_zmod, ad_antisymmetric_simultaneous_diagonalization_lie, Pi.neg_apply, neg_eq_zero]
  refine sum_eq_zero (s := univ) fun c _ => mul_eq_zero.2 ((eq_or_ne (s.w c) 0).symm.imp (fun x => f a c (h ▸ x.bot_lt)) fun x => ?_)
  rw [← row F x, pm, embed_right_real, pow_two]
  simp [mulVec_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_self_zero]
theorem diag_weight_shift (k : (transpose_relation s.L ℚ).det ≠ 0) : orthogonal_idempotent_decomposition_spectral_decomposition_core s.w (h_lift_zmod s E y) := fun i j l => by
  have nd : ∀ u : vec_2 s.N ℂ, (∀ v, u ⬝ᵥ transpose_relation s.L ℂ *ᵥ v = 0) → u = 0 := fun u h => eq_zero_of_vecMul_eq_zero (M := transpose_relation s.L ℂ)
    (fun z => k (Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_det _).trans ((congrArg det (Matrix.ext fun _ _ =>
      Rat.cast_intCast _)).trans (z.trans Rat.cast_zero.symm)))))
    (funext fun a => (dotProduct_single_one _ a).symm.trans ((dotProduct_mulVec _ _ _).symm.trans (h (Pi.single a 1))))
  have sk := ad_skew_orthogonality (L := s.L) (E *ᵥ (I • unit_conjugate y))
  change ∀ u v, (h_lift_zmod s E y *ᵥ u) ⬝ᵥ _ = -(u ⬝ᵥ transpose_relation s.L ℂ *ᵥ h_lift_zmod s E y *ᵥ v) at sk
  have mid : ∀ v a, s.w a ≠ 2 → (h_lift_zmod s E y *ᵥ h_lift_zmod s E y *ᵥ v - h_lift_zmod s E y *ᵥ v) a = 0 := fun v a h => by
    obtain ⟨z, rfl⟩ := surjectivity_alpha F v
    have : ad D.L ℂ (I • unit_conjugate y) * ad D.L ℂ (I • unit_conjugate y) - ad D.L ℂ (I • unit_conjugate y) = (2 : ℂ) • D.filter_add_step y := by
      rw [ad_smul_linear_bilinear_symplectic_bounds, filter_add_step, embed_right_real, smul_mul_smul_comm, I_mul_I, smul_neg, smul_inv_smul₀ two_ne_zero, pow_two, neg_one_smul, neg_add_rev,
        sub_eq_add_neg]
    rw [e2_bv_invertibility F, e2_bv_invertibility F, ← mulVec_sub, mulVec_mulVec z, ← sub_mulVec, this, smul_mulVec, mulVec_smul, Pi.smul_apply]
    exact smul_eq_zero_of_right _ ((dotProduct_mulVec (E a) _ z).trans (by rw [(F.2.2.2.2 a).1 h, zero_dotProduct]))
  have e : ∀ a, (s.w a : ℕ) ≠ s.w j → (Pi.single j 1 : vec_2 s.N ℂ) a = 0 := fun a x => Pi.single_eq_of_ne (fun z => x (by rw [z])) 1
  rw [show h_lift_zmod s E y i j = (h_lift_zmod s E y *ᵥ Pi.single j 1) i by simp]
  by_cases c : s.w i = 0
  · rw [low F hy c, c]; simp [Pi.single_apply]
  by_cases c' : s.w j = 2
  · rw [eq_neg_of_add_eq_zero_left (nd (h_lift_zmod s E y *ᵥ Pi.single j 1 + Pi.single j 1) fun v => by
      rw [add_dotProduct, sk, neg_add_eq_sub, ← dotProduct_sub, ← mulVec_sub]
      exact ad_injective_via_dot_product fun a b x => (eq_or_ne (s.w b) 0).symm.imp (fun z => e a (by omega)) fun z => sub_eq_zero.2 (low F hy z v).symm),
      Pi.neg_apply, Pi.single_apply]
    split_ifs with x
    · rw [x, c']; norm_num
    · exact neg_zero
  have u := mid (Pi.single j 1) i (by omega)
  rw [eq_neg_of_add_eq_zero_left (nd (h_lift_zmod s E y *ᵥ h_lift_zmod s E y *ᵥ Pi.single j 1 + h_lift_zmod s E y *ᵥ Pi.single j 1) fun v => by
    rw [add_dotProduct, sk, sk, sk, neg_neg, ← sub_eq_add_neg, ← dotProduct_sub, ← mulVec_sub]
    exact ad_injective_via_dot_product fun a b x => (eq_or_ne (s.w b) 2).imp (fun z => e a (by omega)) (mid v b)), Pi.sub_apply, Pi.neg_apply] at u
  rw [show (s.w i : ℕ) = 1 by omega, Nat.cast_one, sub_self, ite_self]
  linear_combination -u / 2
end

variable {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p) {R : Type} [CommRing R]
abbrev w_is : Ideal e.W := Ideal.span {(p : e.W)}
structure good_element_structure_graded_factorization_step : Prop where
  fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale
  leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses
  c2 : F.main_rank_bound
  ok : ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, matrix_degree_bounded.Lift a φ) ∧ ∀ φ, matrix_degree_bounded.Lift a φ → ∀ x G, lift_compatibility_condition e a e.sigma_on_W x G → is_eisenstein_conjugate p e.H (e.prod_pow_units a φ) e.sigma_on_W x G
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, matrix_degree_bounded.Lift a φ → ∀ x, ∃ G, is_eisenstein_conjugate p e.H (e.prod_pow_units a φ) e.sigma_on_W x G
  wn : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, matrix_degree_bounded.Lift a φ → ∀ x G, is_eisenstein_conjugate p e.H (e.prod_pow_units a φ) e.sigma_on_W x G → index_type_third_coproduct p e.H e.μ ⊤ G
  ty : ∀ M, ∀ a ∈ e.𝒜 M, ∀ φ, matrix_degree_bounded.Lift a φ → ∀ x x' Y, weight_decomposition_data e.H (e.prod_pow_units a φ) (w_is e) x x' Y →
    algebraic_group_decomposition.comparison_condition (w_is e) Y 1 ∧ (strict_weight_vanishing e.H e.μ Y → x' = x)
  nat : ∀ M M', ∀ a ∈ e.𝒜 M, ∀ b ∈ e.𝒜 M', ∀ φ φ' η Γ, matrix_degree_bounded.Lift a φ → matrix_degree_bounded.Lift b φ' → matrix_degree_bounded.Flat a b η Γ → ∀ x x' Y Y',
    weight_decomposition_data e.H (e.prod_pow_units a φ) (w_is e) x x' Y → weight_decomposition_data e.H (e.prod_pow_units b φ') (w_is e) (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
theorem big_theorem (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) (c2 : F.main_rank_bound) (ok : filtration_structure_module_map_teichmuller_2.lift_uniqueness_condition) (ty : filtration_structure_module_map_teichmuller_2.existence_uniqueness_of_solutions) (nat : filtration_structure_module_map_teichmuller_2.intertwiner_compatibility) (fb : filtration_structure_module_map_teichmuller_2.frobenius_lift_theta_axioms_bundle) (gl_int_to_matrix_R : filtration_structure_module_map_teichmuller_2.parametric_solver_property) :
    filtration_structure_module_map_teichmuller_2.uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => good_element_structure_graded_factorization_step e := fun D C g S => by
  obtain ⟨c₀, -, h0⟩ := ok D C g S
  obtain ⟨c₁, -, h1⟩ := ty _ _ _ g.hH.1
  obtain ⟨c₂, -, h2⟩ := nat _ _ _ g.hH.1
  obtain ⟨c₃, -, h3⟩ := fb _ _ _ g.hH.1
  obtain ⟨c₄, -, h4⟩ := gl_int_to_matrix_R _ _ _ g.hH.1
  refine ⟨c₀ + c₁ + c₂ + c₃ + c₄ + 4, by omega, fun p _ e x l => ?_⟩
  replace h0 := h0 p e x (by omega)
  subst x
  obtain ⟨-, pad, -, p_lifts_to_ring, -⟩ := leaf_2.2 p e.toLoc
  have mu : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; omega)
  have hp := e.v.hp.1
  have pd : filtration_structure_module_map_teichmuller_2.subspace_data_structure p (w_is e) p := ⟨pad.1, pad.1, pad.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _,
    teichmuller_lift_p_odd_prime hp (by omega) pad.2⟩
  refine ⟨fixed_point_neighborhood_convergence, leaf_2, c2, fun M a m => ⟨(h0 M a m).1, fun φ f x G ⟨ψ, k, u⟩ => ((h0 M a m).2 ψ k).2 φ f _ _ x G pad p_lifts_to_ring u⟩,
    fun M a m φ f x => (h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad p_lifts_to_ring).1.exists,
    fun M a m φ f x G u => ((h3 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ x pad p_lifts_to_ring).2 G u).1,
    fun M a m φ f x x' Y t => ?_, fun M M' a m b m' φ φ' η Γ f f' fl x x' Y Y' t t' =>
      h2 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ _ ⊤ η Γ ((h0 M' b m').2 φ' f').1 (fun i => ?_) _ _ x x' Y Y' pd t.1 t t'⟩
  · have T := fun x x' => h1 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x x' pd
    have product_height : cell_lifting_data (w_is e) x x := fun r => sub_self (x r) ▸ zero_mem _
    obtain ⟨⟨Y₁, u, w⟩, z⟩ := T x x product_height
    obtain rfl : Y₁ = 1 := (z _ u).1.1.1.mul_left_cancel ((w _ ((z _ u).2.2.2 x _ product_height u)).trans (mul_one _).symm)
    have ex : filtration_structure_module_map_teichmuller_2.ex e.H ((p : e.W) • (0 : vec_2 e.s.N e.W)) = 1 := by simp [filtration_structure_module_map_teichmuller_2.ex, ad_zero_simultaneous_diagonalization_lie]
    exact ⟨((T x x' t.1).2 Y t).2.1, fun fl => ((h4 ⊤ p e.μ hp (by omega) mu _ _ _ ((h0 M a m).2 φ f).1 _ _ _ x pd).1 0
      fun i z => (z rfl).elim).unique ⟨t.1, Y, t, ((congrArg (Y * ·) ex).trans (mul_one Y)).symm ▸ fl⟩
        ⟨product_height, 1, u, ((one_mul _).trans ex).symm ▸ fun i j l => one_apply_ne fun z => l.ne (by rw [z])⟩⟩
  · have := fl i
    rw [← e.hH.2.1] at this
    simpa only [derivation_compatibility_condition_p_adic_valuation_galois_2, p_adic_data_structure.prod_pow_units, RingHom.id_apply, a.dt, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true] using this

theorem submodule_duality_characterization {G : sq_matrix e.s.N R} : strict_weight_vanishing e.H e.μ G ↔ step_function_structure_entropy_decomposition_determinant e.s.w G := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i; have := e.hH.2.2 j; omega)
theorem is_unit_iff_valuation_ge_one_galois_descent_and_valuation_bounds {z : e.w.V} : IsUnit z ↔ 1 ≤ e.v.ν z := ⟨fun h => by
  obtain ⟨b, x⟩ := h.exists_right_inv
  have := congrArg (fun t : e.w.V => e.v.ν t) x
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at this
  exact this.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuation_power_set_bound _).1 b.2)), fun h => .of_mul_eq_one
    ⟨z.1⁻¹, (e.valuation_power_set_bound _).2 (map_inv₀ e.v.ν z.1 ▸ inv_le_one_of_one_le₀ h)⟩ (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))⟩
theorem valuation_lt_one_iff_nu_lt_one {z : ℂ} : e.w.V.valuation z < 1 ↔ e.v.ν z < 1 := by
  rcases eq_or_ne z 0 with rfl | x
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ (e.v.ν.pos x), ← inv_le_one₀ ((Valuation.pos_iff _).2 x), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.valuation_power_set_bound]
theorem ring_hom_extension_via_determinant (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) {M : ℕ} (a : refined_local_solution_data e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R)
    (left_kernel_of_one_minus_eps : IsUnit (x (of fun i j => a.d i (f j)).det)) (hf : ∀ j, x (f j) ∈ e.ι.range) : ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x := by
  obtain ⟨⟨-, h, max_bound_bounded_arithmetic_instances_3_2⟩, pad, -, -, -, -, real_span_lie, -⟩ := leaf_2.2 p e.toLoc
  have inj : Function.Injective e.ι := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) h))
  have mm : ∀ z : e.w.V, z ∈ IsLocalRing.maximalIdeal _ ↔ e.v.ν z < 1 := fun z => (is_unit_iff_valuation_ge_one_galois_descent_and_valuation_bounds e).not.trans not_le
  have un : ∀ a, IsUnit (e.ι a) → IsUnit a := fun a h => by
    replace h : 1 ≤ e.v.ν a.1 := (is_unit_iff_valuation_ge_one_galois_descent_and_valuation_bounds e).1 h
    exact .of_mul_eq_one ⟨a.1⁻¹, (e.valuation_power_set_bound _).2 ((map_inv₀ e.v.ν a.1.1).trans_le (inv_le_one_of_one_le₀ h))⟩
      (Subtype.ext (mul_inv_cancel₀ fun z => by rw [z] at h; norm_num at h))
  obtain ⟨f₀, etale_and_subring, -⟩ := a.etale_and_subring
  obtain ⟨s, amf_construction⟩ := subring_generated_by_finite_set etale_and_subring
  obtain ⟨_, ⟨S, rfl⟩, l, H⟩ := approximation_in_adic_local_ring (fixed_point_neighborhood_convergence p _ _ a.t ⟨a.list_to_fin_function, a.exists_compl_x⟩ a.etale_and_subring) a.dt e.ι pad.2 (fun z => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (real_span_lie z).imp fun b k => (Ideal.Quotient.eq.2 ((mm _).2 k)).symm)
    ((Ideal.ext fun b => Ideal.Quotient.eq_zero_iff_mem.trans (not_congr ⟨un b, fun u => u.map e.ι⟩)).trans
      (max_bound_bounded_arithmetic_instances_3_2.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ)))) un amf_construction left_kernel_of_one_minus_eps hf
  obtain ⟨ρ, product_triple_le, product_triple_homomorphism, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ 0 ≤ ρ ∧ ∀ z ∈ S, e.v.ν z.1 ≤ ρ := by
    obtain ⟨z, m, k⟩ := (S.image (fun z => e.v.ν z.1) ∪ {0}).exists_max_image id (by simp)
    refine ⟨z, ?_, k 0 (by simp), fun y h => k _ (mem_union_left _ (mem_image_of_mem _ h))⟩
    rcases mem_union.1 m with m | m
    · obtain ⟨y, h, rfl⟩ := mem_image.1 m
      exact (mm y).1 (l (Ideal.subset_span h))
    · exact mem_singleton.1 m ▸ one_pos
  have ad : ∀ (r : ℝ) (y z : e.w.V), e.v.ν y.1 ≤ r → e.v.ν z.1 ≤ r → e.v.ν (y + z).1 ≤ r := fun r y z a b =>
    (e.v.le_add_dup _ _).trans (max_le a b)
  have P : ∀ n, ∀ z ∈ Ideal.span (S : Set e.w.V) ^ n, e.v.ν z.1 ≤ ρ ^ n := fun n => by
    induction n with
    | zero => exact fun z _ => (e.valuation_power_set_bound _).1 z.2
    | succ n ih =>
      refine fun z m => Submodule.mul_induction_on (C := fun z => e.v.ν z.1 ≤ ρ ^ (n + 1)) (pow_succ (Ideal.span (S : Set e.w.V)) n ▸ m)
        (fun y a z b => ?_) (ad _)
      refine (map_mul e.v.ν y.1 z.1).trans_le (pow_succ ρ n ▸ mul_le_mul (ih y a) ?_ (e.v.ν.nonneg _) (pow_nonneg product_triple_homomorphism n))
      exact Submodule.span_induction (p := fun z _ => e.v.ν z.1 ≤ ρ) hρ (e.v.ν.map_zero.trans_le product_triple_homomorphism) (fun y z _ _ => ad _ y z)
        (fun c z _ k => ((map_mul e.v.ν c.1 z.1).trans_le (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.valuation_power_set_bound _).1 c.2))).trans k) b
  have K : ∀ r, (x r).1 ∈ e.K := fun r => (e.hK.2 _).2 fun ε k => by
    obtain ⟨n, u⟩ := exists_pow_lt_of_lt_one k product_triple_le
    obtain ⟨b, w⟩ := H n r
    obtain ⟨c, m, z⟩ := (e.hK.2 _).1 b.1.2 ε k
    exact ⟨c, m, sub_add_sub_cancel (x r).1 b.1.1 c ▸ Top.galois_span_eigenvectors.nonarchimedean_add_le e.v.le_add_dup ((P n _ w).trans_lt u) z⟩
  exact ⟨((e.w.V.subtype.comp x).codRestrict e.K K).codRestrict e.W fun r => (x r).2, rfl⟩
theorem hensel_lift_nilpotent (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) : unit_lifting_property_galois_descent_and_valuation_bounds := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => ring_hom_extension_via_determinant e fixed_point_neighborhood_convergence leaf_2 a⟩

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
