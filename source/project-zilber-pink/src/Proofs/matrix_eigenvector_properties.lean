import Mathlib
import Proofs.galois_descent_valuation_6
import Proofs.lie_algebra_embedding_2
import Proofs.lie_subalgebra_weight_data
import Proofs.galois_multiplicative_map
import Proofs.galois_descent_automorphism
import Proofs.adjoint_matrix_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial

section section_name_41
variable {n : ℕ}

theorem matrix_aeval_eigenvector {M : sq_matrix n ℂ} {w : Fin n → ℂ} {μ : ℂ} (h : M *ᵥ w = μ • w) (P : ℂ[X]) :
    aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem ad_eigenvector_product_eigenvalue (L : structure_alt_jac n) {z u v : Fin n → ℂ} {l m : ℂ} (hu : ad L ℂ z *ᵥ u = l • u)
    (boolean_component_weight : ad L ℂ z *ᵥ v = m • v) : ad L ℂ z *ᵥ (ad L ℂ u *ᵥ v) = (l + m) • (ad L ℂ u *ᵥ v) := by
  rw [almost_complex_lattice_automorphic.L.twisted_discriminant, hu, boolean_component_weight, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

theorem galois_commutes_matrix_vector (σ : ℂ ≃+* ℂ) (M : sq_matrix n ℚ) (z : Fin n → ℂ) :
    σ ∘ (M.map (algebraMap ℚ ℂ) *ᵥ z) = M.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ z) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem eigenvalue_in_charpoly_roots (M : sq_matrix n ℚ) {μ : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z) :
    μ ∈ scaling_factor_existence M := by
  have m0 := minpoly.ne_zero (rational_matrix_is_integral M)
  have e1 := aeval_preserves_eigenvector_galois_descent_and_valuation_bounds h (minpoly ℚ M)
  rw [← aeval_commutes_with_matrix_map, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  exact mem_rootSet.2 ⟨m0, by by_contra kernel_nonzero; exact hz ((smul_eq_zero.1 e1.symm).resolve_left kernel_nonzero)⟩

theorem charpoly_root_has_eigenvector (M : sq_matrix n ℚ) {μ : ℂ} (hμ : μ ∈ scaling_factor_existence M) : ∃ z : Fin n → ℂ, z ≠ 0 ∧ M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z := by
  have hb' := (mem_rootSet.1 hμ).2
  have hch : eval μ ((M.map (algebraMap ℚ ℂ)).charpoly) = 0 := by
    rw [Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly M
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  refine ⟨v, cons_le_sum_pairs, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at boolean_component_weight
  rw [← boolean_component_weight]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem eigenvalue_unique_on_basis_support {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : sq_matrix n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {μ : ℂ} {z : Fin n → ℂ} (hz : M *ᵥ z = μ • z) :
    ∀ j, B.repr z j ≠ 0 → lam j = μ := by
  have h1 : M *ᵥ z = ∑ k, (B.repr z k * lam k) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hB, smul_smul]
  have h2 : μ • z = ∑ k, (B.repr z k * μ) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  have h3 : ∑ k, (B.repr z k * (lam k - μ)) • B k = 0 := by
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, hz, sub_self]
  intro j hj
  have := Fintype.linearIndependent_iff.1 B.linearIndependent _ h3 j
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hj)

theorem eigenvector_is_basis_element {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : sq_matrix n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {j : I} (hj : ∀ k, lam k = lam j → k = j) {z : Fin n → ℂ}
    (hz : M *ᵥ z = lam j • z) : z = B.repr z j • B j := by
  have hc := eigenvalue_unique_on_basis_support B hB hz
  conv_lhs => rw [← B.sum_repr z]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    by_cases h : B.repr z k = 0
    · rw [h, zero_smul]
    · exact absurd (hj k (hc k h)) hk
  · simp

theorem aeval_annihilates_kernel_vector {A : sq_matrix n ℚ} {P : ℚ[X]} (zero_character_bounded_denominator : aeval (0 : ℚ) P = 1) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : A.map (algebraMap ℚ R) *ᵥ w = 0) : (aeval A P).map (algebraMap ℚ R) *ᵥ w = w := by
  rw [aeval_commutes_with_matrix_map, aeval_preserves_eigenvector_galois_descent_and_valuation_bounds (μ := (0 : R)) (by rw [hw, zero_smul]) P, ← map_zero (algebraMap ℚ R),
    aeval_algebraMap_apply, zero_character_bounded_denominator, map_one, one_smul]

theorem matrix_determined_by_basis_action {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M N : sq_matrix n ℂ}
    (h : ∀ j, M *ᵥ B j = N *ᵥ B j) : M = N :=
  Matrix.toLin'.injective (B.ext fun j => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

end section_name_41

theorem generating_element_existence_trivial : uniqueness_via_bilinear_form := by
  classical
  intro D 𝔱 x hmax
  obtain ⟨⟨hx, hsub, hxr⟩, center_eq_comap⟩ := hmax
  by_cases hn : D.n = 0
  · haveI : IsEmpty (Fin D.n) := by rw [hn]; exact Fin.isEmpty'
    have e2_matrix_product : ∀ (R : Type) (u v : Fin D.n → R), u = v := fun _ u v => funext fun i => isEmptyElim i
    have submatrix_2 : ∀ (R : Type) (u v : sq_matrix D.n R), u = v := fun _ u v => Matrix.ext fun i => isEmptyElim i
    refine ⟨1, ⟨⟨⟨fun a => submatrix_2 _ _ _, fun y hy => by rwa [e2_matrix_product ℝ (_ *ᵥ y) y]⟩, by simp, fun a _ => e2_matrix_product _ _ _⟩,
      fun a _ => by rw [e2_matrix_product ℚ a 0]; exact 𝔱.zero_mem, ?_, by omega⟩,
      fun δ _ => ⟨0, submatrix_2 _ _ _⟩, ⟨0, submatrix_2 _ _ _⟩⟩
    exact separable_one.of_dvd (minpoly.dvd ℚ _ (submatrix_2 _ _ _))
  have hxp : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hx
  have hab : ∀ t ∈ 𝔱, ∀ u ∈ 𝔱, ad D.L ℚ t *ᵥ u = 0 := fun t ht u hu => (center_eq_comap u).1 hu t ht
  have ty : ∀ t ∈ 𝔱, ad D.L ℝ (int_to_rat_coe t) *ᵥ x = 0 := fun t u => almost_complex_lattice_automorphic.L.ad_real_span_closure (W := ⊥) (fun y v => by
    rw [almost_complex_lattice_automorphic.L.ad_real_mulVec_coe, hab t u y v]; exact funext fun _ => Rat.cast_zero) x hxr
  have sk := fun t u (z : vec_2 D.n ℂ) (l : ℂ) =>
    almost_complex_lattice_automorphic.LT.ad_L_anticommutes_with (x := z) (l := l) hxp ((almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← almost_complex_lattice_automorphic.LT.embedding_equals_composition_map] at sk
  set H₀ : Submodule ℂ (vec_2 D.n ℂ) := Submodule.span ℂ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n '' (𝔱 : Set (vec_2 D.n ℚ))) with h_mem_ideal
  have hc : ∀ z, z ∈ H₀ ↔ ∀ t ∈ 𝔱, ad D.L ℂ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n t) *ᵥ z = 0 := fun z =>
    (almost_complex_lattice_automorphic.L.span_rational_characterization (R := ℂ)).trans ⟨fun k t u => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1
      fun φ => congrFun ((almost_complex_lattice_automorphic.LT.ad_rational_lift (L := D.L) t ▸ almost_complex_lattice_automorphic.L.linear_map_commutes_matrix_vec φ _ z :).trans ((center_eq_comap _).1 (k φ) t u)) i,
      fun k φ => (center_eq_comap _).2 fun t u => by
        rw [← almost_complex_lattice_automorphic.L.linear_map_commutes_matrix_vec, ← almost_complex_lattice_automorphic.LT.ad_rational_lift, k t u]; exact funext fun _ => φ.map_zero⟩
  have h_linear_map : ∀ z, z ∈ H₀ → ∀ u ∈ H₀, ad D.L ℂ u *ᵥ z = 0 := by
    intro z hz u hu
    have k := (hc z).1 hz
    rw [h_mem_ideal] at hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨t, ht, rfl⟩ := hu; exact k t ht
    | zero => rw [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, Matrix.zero_mulVec]
    | add u v _ _ hu boolean_component_weight => rw [almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, Matrix.add_mulVec, hu, boolean_component_weight, add_zero]
    | smul c u _ hu => rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mulVec, hu, smul_zero]
  have ad_action_zero : ∀ u ∈ H₀, ∀ v ∈ H₀, ad D.L ℂ u *ᵥ v = 0 := fun u hu v boolean_component_weight => h_linear_map v boolean_component_weight u hu
  have ha' : ∀ y, (∀ u ∈ H₀, ad D.L ℂ u *ᵥ (ad D.L ℂ u *ᵥ y) = 0) → y ∈ H₀ := fun y k =>
    (hc y).2 fun t u => (sk t u y 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩))
  have hxH : unit_conjugate x ∈ H₀ := (hc _).2 fun t u => by
    rw [almost_complex_lattice_automorphic.LT.embedding_equals_composition_map, almost_complex_lattice_automorphic.L.ad_complex_lifts_real, ← almost_complex_lattice_automorphic.L.mat_vec_mul_commutes_real_embedding, ty t u]; exact funext fun _ => Complex.ofReal_zero
  have embed_injective_x : ∀ v : vec_2 D.n ℚ, almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n v = 0 → v = 0 := fun v h => funext fun i => by
    have := congrFun h i; simpa [almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding] using this
  have h_involution_fixes : ∀ δ : sq_matrix D.n ℚ, (∀ t ∈ 𝔱, δ *ᵥ t = t) → ∀ z ∈ H₀, δ.map (algebraMap ℚ ℂ) *ᵥ z = z := by
    intro δ hδ z hz
    rw [h_mem_ideal] at hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, ht, rfl⟩ := hu
      calc _ = almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n (δ *ᵥ t) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ t i).symm
        _ = _ := by rw [hδ t ht]
    | zero => rw [Matrix.mulVec_zero]
    | add u v _ _ hu boolean_component_weight => rw [Matrix.mulVec_add, hu, boolean_component_weight]
    | smul c u _ hu => rw [Matrix.mulVec_smul, hu]
  letI := almost_complex_lattice_automorphic.LT.left_right_mul D.L ℂ
  letI := almost_complex_lattice_automorphic.LT.la D.L ℂ
  haveI : LieAlgebra.IsKilling ℂ (vec_2 D.n ℂ) := almost_complex_lattice_automorphic.LT.membership_implies_lie_property D.L ℂ hxp
  let H : LieSubalgebra ℂ (vec_2 D.n ℂ) :=
    { toSubmodule := H₀
      lie_mem' := fun {u v} hu boolean_component_weight => by
        show ad D.L ℂ u *ᵥ v ∈ H₀
        rw [ad_action_zero u hu v boolean_component_weight]; exact H₀.zero_mem }
  haveI : IsLieAbelian H := ⟨fun u v => Subtype.ext (ad_action_zero _ u.2 _ v.2)⟩
  haveI : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => ha' y fun u k =>
    ad_action_zero u k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m u k)) H.le_normalizer⟩
  haveI : IsAddTorsionFree (vec_2 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) :=
    ⟨_, inferInstance, (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, B, w, W⟩ := almost_complex_lattice_automorphic.LT.exists_weight_data b

  choose α hα using fun k => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp k)
  replace hα : ∀ k (h : H), b.baseSupp k h = α k h := fun k h => (LinearMap.congr_fun (hα k) h).symm
  set V : Finset (ι → ℤ) := ((Finset.univ ×ˢ Finset.univ).image (fun p : I × I => w p.1 - w p.2) ∪
    Finset.univ.image w).filter (· ≠ 0) with hV
  let f : (ι → ℤ) → (vec_2 D.n ℂ →ₗ[ℂ] ℂ) := fun v => ∑ k, ((v k : ℤ) : ℂ) • α k
  let g : (ι → ℤ) → (𝔱 →ₗ[ℚ] ℂ) := fun v => ((f v).restrictScalars ℚ) ∘ₗ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n) ∘ₗ 𝔱.subtype
  have hfv : ∀ v z, f v z = ∑ k, ((v k : ℤ) : ℂ) * α k z := fun v z => by
    simp [f, LinearMap.sum_apply]
  have hg : ∀ v ∈ V, LinearMap.ker (g v) ≠ ⊤ := by
    intro v boolean_component_weight htop
    have cons_le_sum_pairs : v ≠ 0 := (Finset.mem_filter.1 boolean_component_weight).2
    obtain ⟨h, hh⟩ := almost_complex_lattice_automorphic.LT.base_supp_preimage_exists b (fun k => ((v k : ℤ) : ℂ))
    have h_homogeneous_in_set : ∀ z ∈ H₀, f v z = 0 := by
      intro z hz
      rw [h_mem_ideal] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : (⟨t, ht⟩ : 𝔱) ∈ LinearMap.ker (g v))
      | zero => exact map_zero _
      | add u v' _ _ hu hv' => rw [map_add, hu, hv', add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have e1 := h_homogeneous_in_set h.1 h.2
    rw [hfv] at e1
    have e2 : ((∑ k, v k * v k : ℤ) : ℂ) = 0 := by
      rw [← e1]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_; rw [← hα, hh]
    have g_inverse_lipschitz : ∑ k, v k * v k = 0 := by exact_mod_cast e2
    apply cons_le_sum_pairs; funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).1 g_inverse_lipschitz k (Finset.mem_univ _)
    simpa using this
  obtain ⟨a', -, ha'⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (K := ℚ) (M := 𝔱)
    (Finset.univ : Finset V) (fun v => LinearMap.ker (g v.1)) (fun v => hg v.1 v.2)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _))
  have coeff_eval_eq : ∀ v ∈ V, f v (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a'.1) ≠ 0 := fun v boolean_component_weight h0 =>
    ha' (Set.mem_iUnion₂.2 ⟨⟨v, boolean_component_weight⟩, Finset.mem_univ _, (LinearMap.mem_ker.2 h0 : a' ∈ LinearMap.ker (g v))⟩)
  set a : vec_2 D.n ℚ := a'.1 with a_norm_sq
  have ha : a ∈ 𝔱 := a'.2
  set hA : H := ⟨almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ with x_minus_base
  set lam : I → ℂ := fun j => ∑ k, ((w j k : ℤ) : ℂ) * b.baseSupp k hA with is_homogeneous_2
  have lam_exists : ∀ j, lam j = f (w j) (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a) := fun j => by
    rw [hfv]; exact Finset.sum_congr rfl fun k _ => by rw [hα]
  have h_separation_bound : ∀ j j', w j ≠ w j' → lam j ≠ lam j' := by
    intro j j' kernel_nonzero heq
    have boolean_component_weight : w j - w j' ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, j'), by simp, rfl⟩),
      sub_ne_zero.2 kernel_nonzero⟩
    apply coeff_eval_eq _ boolean_component_weight
    have e : f (w j - w j') (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a) = lam j - lam j' := by
      rw [lam_exists, lam_exists, hfv, hfv, hfv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
    rw [e, heq, sub_self]
  have hnz : ∀ j, w j ≠ 0 → lam j ≠ 0 := by
    intro j kernel_nonzero heq
    have boolean_component_weight : w j ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), kernel_nonzero⟩
    exact coeff_eval_eq _ boolean_component_weight (by rw [← lam_exists]; exact heq)
  have h_weierstrass_p_eval : ∀ j, ad D.L ℂ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a) *ᵥ B j = lam j • B j := fun j => W.span_covers_top hA j
  have h_chart_def : (ad D.L ℚ a).map (algebraMap ℚ ℂ) = ad D.L ℂ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a) := (almost_complex_lattice_automorphic.LT.ad_rational_lift a).symm
  have eigenvalue_lower_bound : ∀ j, (ad D.L ℚ a).map (algebraMap ℚ ℂ) *ᵥ B j = lam j • B j := fun j => by rw [h_chart_def]; exact h_weierstrass_p_eval j
  have hr : ∀ j, lam j ∈ scaling_factor_existence (ad D.L ℚ a) := fun j => eigenvalue_in_charpoly_roots _ (B.ne_zero j) (eigenvalue_lower_bound j)

  set A := ad D.L ℚ a with ha_def_2
  have property_at_A := minpoly.ne_zero (rational_matrix_is_integral A)
  obtain ⟨P, h_injective_2, hP⟩ := almost_complex_lattice_automorphic.transfer_structure_congruence.galois_equivariant_multiplicative_maps.Z_F_family (minpoly ℚ A) property_at_A
  set δ₀ := aeval A P with hδ₀
  have h_local_choice : δ₀.map (algebraMap ℚ ℂ) = aeval (A.map (algebraMap ℚ ℂ)) P := aeval_commutes_with_matrix_map A P
  have h_coefficient_2 : ∀ j, δ₀.map (algebraMap ℚ ℂ) *ᵥ B j = aeval (lam j) P • B j := fun j => by
    rw [h_local_choice]; exact aeval_preserves_eigenvector_galois_descent_and_valuation_bounds (eigenvalue_lower_bound j) P
  obtain ⟨t₀, ht₀, h_t0_ne_zero_2⟩ : ∃ t ∈ 𝔱, t ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have i0 : Fin D.n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hm : (Pi.single i0 (1 : ℚ) : vec_2 D.n ℚ) ∈ 𝔱 := (center_eq_comap _).2 fun t ht => by
      rw [hcon t ht, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, Matrix.zero_mulVec]
    have := congrFun (hcon _ hm) i0
    simp at this
  have h_zero_in_set : (0 : ℂ) ∈ scaling_factor_existence A := by
    refine eigenvalue_in_charpoly_roots A (z := almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n t₀) (fun h => h_t0_ne_zero_2 (embed_injective_x _ h)) ?_
    rw [h_chart_def, ← almost_complex_lattice_automorphic.LT.ad_product_commutes_with_embedding, hab a ha t₀ ht₀, map_zero, zero_smul]
  have hP0 : aeval (0 : ℂ) P = 1 := by
    have := (hP 0 h_zero_in_set).2 0 h_zero_in_set (by rwa [add_zero])
    rw [add_zero] at this
    exact (mul_eq_left₀ (hP 0 h_zero_in_set).1).1 this.symm
  have zero_character_bounded_denominator : aeval (0 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero, hP0, map_one]
  have delta_ad_commute : ∀ u, δ₀ * ad D.L ℚ u = ad D.L ℚ (δ₀ *ᵥ u) * δ₀ := by
    have hF : ad_derivation_complement D.L (δ₀.map (algebraMap ℚ ℂ)) = 0 := by
      refine B.ext fun j => ?_
      rw [LinearMap.zero_apply]
      refine Matrix.toLin'.injective (B.ext fun j' => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, ad_derivation_complement_formula, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_coefficient_2, h_coefficient_2, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, sub_eq_zero]
      by_cases h0 : ad D.L ℂ (B j) *ᵥ B j' = 0
      · rw [h0, Matrix.mulVec_zero, smul_zero]
      have hb := ad_eigenvector_product_eigenvalue D.L (h_weierstrass_p_eval j) (h_weierstrass_p_eval j')
      rw [← h_chart_def] at hb
      rw [h_local_choice, aeval_preserves_eigenvector_galois_descent_and_valuation_bounds hb, (hP _ (hr j)).2 _ (hr j') (eigenvalue_in_charpoly_roots A h0 hb)]
    intro u
    have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (u i))) hF
    simp only [ad_derivation_complement_formula, LinearMap.zero_apply, sub_eq_zero] at e
    rw [← ad_map_ring_hom_galois_descent_and_valuation_bounds,
      show (δ₀.map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (u i)) =
        fun i => algebraMap ℚ ℂ ((δ₀ *ᵥ u) i) from
        funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ u k).symm,
      ← ad_map_ring_hom_galois_descent_and_valuation_bounds, ← Matrix.map_mul, ← Matrix.map_mul] at e
    exact Matrix.map_injective (algebraMap ℚ ℂ).injective e
  have differentiability_of_matrix_determinant : δ₀.det ≠ 0 := aeval_det_ne_zero_of_eval_ne_zero fun b hb => (hP b hb).1
  have hAx : A.map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
    rw [ad_map_ring_hom_galois_descent_and_valuation_bounds]
    have : (fun i => algebraMap ℚ ℝ (a i)) = int_to_rat_coe a := funext fun i => by simp [int_to_rat_coe]
    rw [this]; exact ty a ha
  have hfx : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by rw [rat_cast_eq_algebra_map]; exact aeval_annihilates_kernel_vector zero_character_bounded_denominator hAx
  have h_single_step : ∀ t ∈ 𝔱, δ₀ *ᵥ t = t := fun t ht => by
    have := aeval_annihilates_kernel_vector (R := ℚ) (w := t) zero_character_bounded_denominator (by simpa using hab a ha t ht)
    simpa using this
  have is_toroidal_hom : filtration_structure_module_map_teichmuller_2.is_toroidal_homomorphism D 𝔱 δ₀ := ⟨(rational_intertwining_fixed_point_condition D hx delta_ad_commute differentiability_of_matrix_determinant hfx).2.2, differentiability_of_matrix_determinant, h_single_step⟩
  have h_separable_3 : (minpoly ℚ δ₀).Separable := (unit_eigenvalue_condition_holds D x hx δ₀ delta_ad_commute differentiability_of_matrix_determinant hfx).2.1
  have hwl : ∀ j j', lam j = lam j' → w j = w j' := fun j j' h => by
    by_contra kernel_nonzero; exact h_separation_bound j j' kernel_nonzero h
  have hPl : ∀ j j', aeval (lam j) P = aeval (lam j') P → w j = w j' := fun j j' h => hwl j j' (h_injective_2 (hr j) (hr j') h)
  have h_mul_nonneg_2 : ∀ j, aeval (lam j) P ∈ scaling_factor_existence δ₀ := fun j => eigenvalue_in_charpoly_roots δ₀ (B.ne_zero j) (h_coefficient_2 j)
  have h_fixed_in_t : ∀ v, δ₀ *ᵥ v = v → v ∈ 𝔱 := by
    intro v boolean_component_weight
    have hvc : δ₀.map (algebraMap ℚ ℂ) *ᵥ almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n v = (1 : ℂ) • almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n v := by
      rw [one_smul]
      calc _ = almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n (δ₀ *ᵥ v) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ v i).symm
        _ = _ := by rw [boolean_component_weight]
    have co_intertwining := eigenvalue_unique_on_basis_support B h_coefficient_2 hvc
    have hmem : almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n v ∈ H₀ := by
      rw [← B.sum_repr (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases h : B.repr (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n v) j = 0
      · rw [h, zero_smul]; exact H₀.zero_mem
      · have e1 : aeval (lam j) P = aeval (0 : ℂ) P := by rw [co_intertwining j h, hP0]
        have e2 : lam j = 0 := h_injective_2 (hr j) h_zero_in_set e1
        have g_inverse_lipschitz : w j = 0 := by by_contra hw; exact hnz j hw e2
        exact H₀.smul_mem _ (W.tor j g_inverse_lipschitz)
    refine (center_eq_comap v).2 fun t ht => embed_injective_x _ ?_
    rw [almost_complex_lattice_automorphic.LT.ad_product_commutes_with_embedding]; exact (hc _).1 hmem t ht
  have h_factorization_13 : D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 := by
    have hI : Fintype.card I = D.n := by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    have hz := W.card
    have hrk := almost_complex_lattice_automorphic.LT.finrank_H_eq_card_index b
    have hle : Module.finrank ℂ H₀ ≤ Module.finrank ℚ 𝔱 := by
      set e := Module.finBasis ℚ 𝔱
      have exists_integer_valued_element_sharing_kernel : H₀ ≤ Submodule.span ℂ (Set.range fun i => almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n (e i : vec_2 D.n ℚ)) := by
        rw [h_mem_ideal, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        have ht' : t = ∑ i, e.repr ⟨t, ht⟩ i • (e i : vec_2 D.n ℚ) := by
          have := congrArg Subtype.val (e.sum_repr ⟨t, ht⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at this
          exact this.symm
        rw [ht', map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      calc Module.finrank ℂ H₀ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n (e i : vec_2 D.n ℚ))) :=
            Submodule.finrank_mono exists_integer_valued_element_sharing_kernel
        _ ≤ Fintype.card (Fin (Module.finrank ℚ 𝔱)) := finrank_range_le_card _
        _ = _ := Fintype.card_fin _
    have hH : Module.finrank ℂ H.toSubmodule = Module.finrank ℂ H₀ := rfl
    have card_pos_3 : 0 < Fintype.card ι := by
      rw [← hrk, hH]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, Submodule.subset_span ⟨t₀, ht₀, rfl⟩⟩,
        fun h => h_t0_ne_zero_2 (embed_injective_x _ (congrArg Subtype.val h))⟩
    obtain ⟨j₀, sieve_bound_2⟩ : ∃ j, w j = 0 := by
      by_contra hcon; push_neg at hcon
      have : (Finset.univ.filter fun j => w j = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hcon j
      omega
    set T := Finset.univ.filter fun j => w j ≠ 0 with hT
    have h_continuous_4 : T.card + Fintype.card ι = D.n := by
      rw [← hz, ← hI, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hinj : Set.InjOn (fun j => aeval (lam j) P) (insert j₀ T : Finset I) := by
      intro j hj j' hj' h
      have e := hPl j j' h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hT, Finset.mem_filter] at hj hj'
      by_cases hw : w j = 0
      · rcases hj with rfl | hj; rcases hj' with rfl | hj'
        · rfl
        · exact absurd (e.symm.trans hw) hj'.2
        · exact absurd hw hj.2
      · exact W.inj j j' e hw
    have hsub : (insert j₀ T).image (fun j => aeval (lam j) P) ⊆ ((minpoly ℚ δ₀).aroots ℂ).toFinset := by
      intro μ hμ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hμ
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (rational_matrix_is_integral δ₀), (mem_rootSet.1 (h_mul_nonneg_2 j)).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp [hT, sieve_bound_2])] at h1
    have h2 : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ (minpoly ℚ δ₀).natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))
    omega

  have h_toroidal_implies_poly : ∀ δ, filtration_structure_module_map_teichmuller_2.is_toroidal_homomorphism D 𝔱 δ → ∃ Q : ℚ[X], δ = aeval δ₀ Q := by
    intro δ hδ
    obtain ⟨⟨delta_pow_ne_zero, -⟩, -, h_delta_le_t⟩ := hδ
    have preservation : δ * A = A * δ := by rw [ha_def_2, delta_pow_ne_zero a, h_delta_le_t a ha]
    have h_eigenvalue_eq : ∀ z, ad D.L ℂ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a) *ᵥ (δ.map (algebraMap ℚ ℂ) *ᵥ z) =
        δ.map (algebraMap ℚ ℂ) *ᵥ (ad D.L ℂ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a) *ᵥ z) := fun z => by
      rw [← h_chart_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, preservation]
    have hact : ∀ j, ∃ c : ℂ, δ.map (algebraMap ℚ ℂ) *ᵥ B j = c • B j ∧ (w j = 0 → c = 1) := by
      intro j
      by_cases hw : w j = 0
      · exact ⟨1, by rw [one_smul]; exact h_involution_fixes δ h_delta_le_t (B j) (W.tor j hw), fun _ => rfl⟩
      · refine ⟨_, eigenvector_is_basis_element B h_weierstrass_p_eval (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw)) ?_,
          fun h => absurd h hw⟩
        rw [h_eigenvalue_eq, h_weierstrass_p_eval, Matrix.mulVec_smul]
    choose c h_nonvanishing_6 hc1 using hact
    let F : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then c h.choose else 0
    have hFc : ∀ j, F (aeval (lam j) P) = c j := by
      intro j
      have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
      simp only [F, dif_pos h]
      have hw := hPl _ _ h.choose_spec
      by_cases h0 : w j = 0
      · rw [hc1 _ (hw.trans h0), hc1 _ h0]
      · rw [W.inj _ _ hw (by rwa [hw])]
    have hroots : ∀ μ ∈ scaling_factor_existence δ₀, ∃ j, aeval (lam j) P = μ := by
      intro μ hμ
      obtain ⟨z, norm_nonneg_z, hz⟩ := charpoly_root_has_eigenvector δ₀ hμ
      obtain ⟨j, hj⟩ : ∃ j, B.repr z j ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply norm_nonneg_z
        rw [← B.sum_repr z]; simp [hcon]
      exact ⟨j, eigenvalue_unique_on_basis_support B h_coefficient_2 hz j hj⟩
    have hequiv : ∀ σ : fixed_weight_structure, ∀ μ ∈ (minpoly ℚ δ₀).rootSet ℂ, σ (F μ) = F (σ μ) := by
      intro σ μ hμ
      obtain ⟨j, rfl⟩ := hroots μ hμ
      have sigma_b_ne_zero : A.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (lam j) • (σ ∘ B j) := by
        rw [← galois_commutes_matrix_vector, eigenvalue_lower_bound j, almost_complex_lattice_automorphic.LT.tensor_product_smul_compat]
      have h_sigma_exists_2 : σ ∘ B j ≠ 0 := almost_complex_lattice_automorphic.LT.sigma_preserves_nonzero_lie_subalgebra_classification σ (B.ne_zero j)
      obtain ⟨k, hk⟩ : ∃ k, B.repr (σ ∘ B j) k ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply h_sigma_exists_2
        rw [← B.sum_repr (σ ∘ B j)]; simp [hcon]
      have hlk : lam k = σ (lam j) := eigenvalue_unique_on_basis_support B eigenvalue_lower_bound sigma_b_ne_zero k hk
      rw [aeval_eigenvalue_map, ← hlk, hFc, hFc]
      by_cases hwk : w k = 0
      · have k_le_iterate : lam k = 0 := by simp [is_homogeneous_2, hwk]
        have hlj : lam j = 0 := by rw   [k_le_iterate] at hlk; exact (map_eq_zero σ).1 hlk.symm
        have w_nonzero : w j = 0 := by by_contra hw; exact hnz j hw hlj
        rw [hc1 j w_nonzero, hc1 k hwk, map_one]
      · have has_deriv_at_smul_single := eigenvector_is_basis_element B eigenvalue_lower_bound (j := k)
          (fun k' hk' => W.inj k' k (hwl k' k hk') (by rw [hwl k' k hk']; exact hwk)) (z := σ ∘ B j) (by rw [hlk]; exact sigma_b_ne_zero)
        have e1 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (c j) • (σ ∘ B j) := by
          rw [← galois_commutes_matrix_vector, h_nonvanishing_6, almost_complex_lattice_automorphic.LT.tensor_product_smul_compat]
        have e2 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = c k • (σ ∘ B j) := by
          conv_lhs => rw [has_deriv_at_smul_single]
          rw [Matrix.mulVec_smul, h_nonvanishing_6, smul_smul, mul_comm, ← smul_smul, ← has_deriv_at_smul_single]
        exact smul_left_injective ℂ h_sigma_exists_2 (e1.symm.trans e2)
    obtain ⟨Q, hQ⟩ := lagrange_interp_poly (minpoly ℚ δ₀) F hequiv
    refine ⟨Q, Matrix.map_injective (algebraMap ℚ ℂ).injective (matrix_determined_by_basis_action B fun j => ?_)⟩
    show δ.map (algebraMap ℚ ℂ) *ᵥ B j = (aeval δ₀ Q).map (algebraMap ℚ ℂ) *ᵥ B j
    rw [h_nonvanishing_6, aeval_commutes_with_matrix_map, aeval_preserves_eigenvector_galois_descent_and_valuation_bounds (h_coefficient_2 j) Q, hQ _ (h_mul_nonneg_2 j), hFc]
  have h_ad_action_eq : ∀ z, ad D.L ℂ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a) *ᵥ (ad D.L ℂ (unit_conjugate x) *ᵥ z) =
      ad D.L ℂ (unit_conjugate x) *ᵥ (ad D.L ℂ (almost_complex_lattice_automorphic.LT.rational_to_complex_matrix_embedding D.n a) *ᵥ z) := fun z => by
    rw [almost_complex_lattice_automorphic.L.twisted_discriminant, (hc _).1 hxH a ha, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, Matrix.zero_mulVec, zero_add]
  have eigenvector_scaling : ∀ j, ∃ d : ℂ, ad D.L ℂ (unit_conjugate x) *ᵥ B j = d • B j ∧ (w j = 0 → d = 0) := by
    intro j
    by_cases hw : w j = 0
    · exact ⟨0, by rw [zero_smul]; exact ad_action_zero _ hxH _ (W.tor j hw), fun _ => rfl⟩
    · exact ⟨_, eigenvector_is_basis_element B h_weierstrass_p_eval (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw))
        (by rw [h_ad_action_eq, h_weierstrass_p_eval, Matrix.mulVec_smul]), fun h => absurd h hw⟩
  choose d d_le_b moller_character_formula using eigenvector_scaling
  let G : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then d h.choose else 0
  have h_log_height_bound_11 : ∀ j, G (aeval (lam j) P) = d j := by
    intro j
    have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
    simp only [G, dif_pos h]
    have hw := hPl _ _ h.choose_spec
    by_cases h0 : w j = 0
    · rw [moller_character_formula _ (hw.trans h0), moller_character_formula _ h0]
    · rw [W.inj _ _ hw (by rwa [hw])]
  set S : Finset ℂ := Finset.univ.image fun j => aeval (lam j) P
  refine ⟨δ₀, ⟨is_toroidal_hom, h_fixed_in_t, h_separable_3, h_factorization_13⟩, h_toroidal_implies_poly, Lagrange.interpolate S id G, ?_⟩
  have hqc : matrix_degree_bounded.le_pow_base_bound δ₀ = δ₀.map (algebraMap ℚ ℂ) := by
    ext i j; show (((δ₀ i j : ℚ) : ℝ) : ℂ) = algebraMap ℚ ℂ (δ₀ i j); simp
  rw [hqc]
  refine matrix_determined_by_basis_action B fun j => ?_
  show ad D.L ℂ (unit_conjugate x) *ᵥ B j = _
  have extended_node_to_base := Lagrange.eval_interpolate_at_node (s := S) (v := id) G (Set.injOn_id _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [id] at extended_node_to_base
  rw [d_le_b, matrix_aeval_eigenvector (h_coefficient_2 j), Polynomial.coe_aeval_eq_eval, extended_node_to_base, h_log_height_bound_11]

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
