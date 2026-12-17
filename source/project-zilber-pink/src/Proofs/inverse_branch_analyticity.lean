import Proofs.analytic_division_and_factorization
import Proofs.projector_transform_id
import Proofs.entrywise_matrix_regularity
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
open Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms arc_relation_property)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt unit_product stability_inverse)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V mul_eq_I_smul_galois_analytic_approximation_2 gamma_decomposition_galois_analytic_approximation)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {g : sq_matrix D.n ℂ}

theorem determinant_of_identity_is_zero : D.co x x = 0 := by
  rw [data_bundle_almost_complex_lattice_automorphic.co, show D.pm x *ᵥ unit_conjugate x = 0 from N.matrix_regularity_and_sqrt.neg_sqrt_vec_ker (N.matrix_regularity_and_sqrt.ad_self_zero _), mulVec_zero, smul_zero]
theorem e2_at_zero_is_one : D.e2 0 = 1 := by rw [data_bundle_almost_complex_lattice_automorphic.e2, L.ad_zero_simultaneous_diagonalization_lie]; simp
theorem shift_identity_analytic_inverse_branch (g : sq_matrix D.n ℂ) (x : vec_2 D.n ℝ) : D.twisted_determinant g x = D.twisted_determinant (g * D.e2 (D.co D.y₀ x)) D.y₀ := by
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, determinant_of_identity_is_zero, e2_at_zero_is_one, mul_one, mul_assoc _ g]
theorem family_in_subalgebra {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → sq_matrix D.n ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) (x : vec_2 D.n ℝ) :
    (fun p => D.twisted_determinant (A p) x) ∈ 𝓡 := by
  have k := ((((matrix_entrywise_polynomial_growth_bound.const (D.filter_add_step D.y₀)).mul h).mul (matrix_entrywise_polynomial_growth_bound.const (D.e2 (D.co D.y₀ x)))).mul (matrix_entrywise_polynomial_growth_bound.const (D.filter_add_step D.y₀))).add
    (matrix_entrywise_polynomial_growth_bound.const (1 - D.filter_add_step D.y₀))
  convert sum_mem fun (σ : Equiv.Perm (Fin D.n)) (_ : σ ∈ Finset.univ) => 𝓡.smul_mem
    (prod_mem fun i (_ : i ∈ Finset.univ) => k (σ i) i) ((Equiv.Perm.sign σ : ℤ) : ℂ) using 1
  ext p
  simp only [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, det_apply', Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
def inverse_branch_def (x : vec_2 D.n ℝ) (g : sq_matrix D.n ℂ) : vec_2 D.n ℝ := Classical.epsilon (is_fixed_point_condition D g x)
theorem inverse_branch_satisfies_equation (h : ∃ y, is_fixed_point_condition D g x y) : is_fixed_point_condition D g x (inverse_branch_def x g) := Classical.epsilon_spec h
theorem map_ofReal_mul_vec_commutes (g : sq_matrix D.n ℝ) (w : vec_2 D.n ℝ) : g.map ofReal *ᵥ unit_conjugate w = unit_conjugate (g *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec ofRealHom g w i).symm
theorem real_inverse_unique {g : sq_matrix D.n ℝ} (t : is_fixed_point_condition D (g.map ofReal) x y) : y = g *ᵥ x := by
  have e := t.2
  rw [map_ofReal_mul_vec_commutes, show unit_conjugate y - unit_conjugate (g *ᵥ x) = unit_conjugate (y - g *ᵥ x) from funext fun i => (ofReal_sub _ _).symm] at e
  have := congrArg (D.embed_right_real y *ᵥ ·) e
  beta_reduce at this
  rw [mulVec_mulVec, mul_eq_I_smul_galois_analytic_approximation_2 t.1, smul_mulVec, e, N.matrix_regularity_and_sqrt.ad_map_eq, map_ofReal_mul_vec_commutes] at this
  exact sub_eq_zero.1 (funext fun i => by simpa [unit_conjugate] using congrArg im (congrFun this i))
theorem ad_int_cast_ring_hom_map (R : Type) [CommRing R] (v : vec_2 D.n ℤ) :
    ad D.L R (fun i => (v i : R)) = (Int.castRingHom R).mapMatrix (ad D.L ℤ v) := by
  ext i j; simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
theorem mono (p : Polynomial ℂ) (h : ∀ ζ : ℂ, 0 ≤ ζ.im → p.eval ζ ≠ 0) : ‖p.eval 0‖ ≤ ‖p.eval I‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im < 0) → ‖(s.map (0 - ·)).prod‖ ≤ ‖(s.map (I - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
      refine mul_le_mul ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (ih fun a m => h a (Multiset.mem_cons_of_mem m))
        (norm_nonneg _) (norm_nonneg _)
      have := h r (Multiset.mem_cons_self _ _)
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, zero_re, zero_im, I_re, I_im]
      linarith
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (k _ fun r m => not_le.1 fun c => h r c (Polynomial.isRoot_of_mem_roots m)) (norm_nonneg _)
theorem poly_eval_comp (a : D.cone_data_approximation_admissibility) (g : sq_matrix D.n ℂ) (c : Fin a.m → ℂ) (x : vec_2 D.n ℝ) :
    ∃ p : Polynomial ℂ, ∀ ζ, p.eval ζ = D.twisted_determinant (g * D.e2 (a.cone_vector (ζ • c))) x := by
  have k : is_polynomial_function_analytic_geometry_and_lie_algebra (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range fun ζ : ℂ => ζ • c := fun j =>
    (AlgHom.mem_range _).2 ⟨Polynomial.X * Polynomial.C (c j), by rw [map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl⟩
  obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 (family_in_subalgebra ((matrix_entrywise_polynomial_growth_bound.const g).mul (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (D := D) (k.cluster_set_def fun j i => (a.N j i : ℂ)))) x)
  exact ⟨p, fun ζ => Eq.trans (by simp [Polynomial.aeval_fn_apply]) (congrFun hp ζ)⟩
def grw {X : Type} (ν : X → ℝ) (h : ∀ x, 1 ≤ ν x) : Subalgebra ℂ (X → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * ν x ^ c}
  mul_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C * C', c + c', mul_nonneg p p', fun x => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (a x) (b x) (norm_nonneg _) ((norm_nonneg _).trans (a x))⟩
  add_mem' := fun ⟨C, c, p, a⟩ ⟨C', c', p', b⟩ => ⟨C + C', c + c', add_nonneg p p', fun x => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((a x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p))
      ((b x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h x) (by omega)) p')))⟩
  algebraMap_mem' r := ⟨‖r‖, 0, norm_nonneg _, fun x => by simp⟩
theorem analytic_composition_real_to_complex {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : vec_2 D.n ℝ → ℂ}
    (h : D.smooth_decay_condition f) {c : E → vec_2 D.n ℝ} {p : E} (m : ∀ᶠ q in 𝓝 p, c q ∈ D.X)
    (a : AnalyticAt ℂ (fun q => D.co D.y₀ (c q)) p) : AnalyticAt ℂ (fun q => f (c q)) p := by
  obtain ⟨φ, d, e⟩ := h
  obtain ⟨U, h1, h2, h3⟩ := _root_.eventually_nhds_iff.1 (m.and a.eventually_analyticAt)
  have k := d.comp (fun q hq => (h1 q hq).2.differentiableAt.differentiableWithinAt) fun q (hq : q ∈ U) =>
    ⟨_, (h1 q hq).1, rfl⟩
  exact (differentiable_implies_analytic_opaque h2 k.continuousOn (fun q hq v => DifferentiableAt.comp (f := fun t : ℂ => q + t • v) 0
    (k.differentiableAt (h2.mem_nhds (by simpa using hq))) (by fun_prop)) p h3).congr (m.mono fun q hq => (e _ hq).symm)

variable (property_N : structural_axioms)
include property_N
theorem trace_via_single_entries (hx : x ∈ D.X) (a : is_good_transform D g) (t : is_fixed_point_condition D g x y) : inverse_branch_def x g = y :=
  (((property_N D).2.2 x hx).2.2.2 g y a t).1 _ (inverse_branch_satisfies_equation ⟨y, t⟩)
theorem hom_composition_action (hx : x ∈ D.X) (a : is_good_transform D g) (t : is_fixed_point_condition D g x y) {g' y'} (a' : is_good_transform D g') :
    is_fixed_point_condition D g' y y' ↔ is_fixed_point_condition D (g' * g) x y' := (((property_N D).2.2 x hx).2.2.2 g y a t).2.1 g' y' a'
theorem co_exp_ad_eq_xi (galois_span : N.spectral_data_statement) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : E → sq_matrix D.n ℂ} {p : E} (hx : x ∈ D.X)
    (analytic : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt p) G) (ga : ∀ q, is_good_transform D (G q)) (t : is_fixed_point_condition D (G p) x y) : (∀ᶠ q in 𝓝 p, is_fixed_point_condition D (G q) x (inverse_branch_def x (G q))) ∧
      Tendsto (fun q => inverse_branch_def x (G q)) (𝓝 p) (𝓝[D.X] y) ∧ AnalyticAt ℂ (fun q => D.co D.y₀ (inverse_branch_def x (G q))) p := by
  obtain ⟨Φ, phi_is_analytic, -, h⟩ := galois_span D _ zero_mem_V y t.1
  have u := mul_nonsing_inv _ (ga p).1
  have a1 := matrix_entrywise_polynomial_growth_bound.analytic (A := fun q => (G q * (G p)⁻¹ : sq_matrix D.n ℂ)) (analytic.mul (matrix_entrywise_polynomial_growth_bound.const _))
  have t1 : Tendsto (fun q => G q * (G p)⁻¹) (𝓝 p) (𝓝 1) := by rw [← u]; exact a1.continuousAt.tendsto
  have k : ∀ O ∈ 𝓝[D.X] y, ∀ᶠ q in 𝓝 p, inverse_branch_def x (G q) ∈ O ∧ is_fixed_point_condition D (G q) x (inverse_branch_def x (G q)) ∧
      Φ (G q * (G p)⁻¹ : sq_matrix D.n ℂ) = D.co D.y₀ (inverse_branch_def x (G q)) := fun O hO => (t1.eventually (h O hO)).mono fun q hq => by
    have a2 := unit_product (ga q) (stability_inverse (ga p) u)
    obtain ⟨y', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hq a2
    rw [hom_composition_action property_N hx (ga p) t a2, nonsing_inv_mul_cancel_right _ _ (ga p).1] at k_leq_R_bound
    rw [trace_via_single_entries property_N hx (ga q) k_leq_R_bound]; exact ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T.symm⟩
  exact ⟨(k _ univ_mem).mono fun q h => h.2.1, fun O hO => (k O hO).mono fun q h => h.1,
    (phi_is_analytic.comp_of_eq a1 u).congr ((k _ univ_mem).mono fun q h => h.2.2)⟩
variable (a : D.cone_data_approximation_admissibility)
theorem e2_is_unit (z : Fin a.m → ℂ) : is_good_transform D (D.e2 (a.cone_vector z)) := (property_N D).1 _ (by
  simp only [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, L.ad_finset_sum, L.ad_smul_linear_bilinear_symplectic_bounds, ad_int_cast_ring_hom_map, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, ← map_mul, (a.mapped_G_satisfies_condition _ _ _).2, map_zero, smul_zero, Finset.sum_const_zero])
theorem e2_product_one {z z' : Fin a.m → ℂ} (h : z + z' = 0) : D.e2 (a.cone_vector z) * D.e2 (a.cone_vector z') = 1 := by
  rw [← (property_N D).2.1, h, show a.cone_vector 0 = 0 by simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector], e2_at_zero_is_one]
theorem indicator_nnreal_module_map_teichmuller (M : ℕ) (n : Fin a.m → ℤ) :
    ∃ γ ∈ D.tag_of M, preserves_structure D.L D.y₀ γ ∧ integer_cast_bound_at_level D γ = D.e2 (a.cone_vector fun j => 2 * M * n j) := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin a.m → ℤ) → sq_matrix D.n ℤ, ∀ n, B n = 1 + (M : ℤ) • ((2 : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) +
    (2 * M : ℤ) • ad D.L ℤ (∑ j, n j • a.N j) ^ 2) := ⟨_, fun _ => rfl⟩
  have e : ∀ n, (Int.castRingHom ℂ).mapMatrix (B n) = D.e2 (a.cone_vector fun j => 2 * M * n j) := fun n => by
    rw [show (a.cone_vector fun j => 2 * M * n j) = (2 * M : ℂ) • fun i => ((∑ j, n j • a.N j) i : ℂ) by
      ext i; simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Finset.mul_sum, mul_assoc], data_bundle_almost_complex_lattice_automorphic.e2, L.ad_smul_linear_bilinear_symplectic_bounds, ad_int_cast_ring_hom_map, hB, map_add, map_one, map_zsmul,
      map_add, map_zsmul, map_zsmul, map_pow, smul_pow]
    module
  have inj : Function.Injective ((Int.castRingHom ℂ).mapMatrix : sq_matrix D.n ℤ →+* sq_matrix D.n ℂ) :=
    Matrix.map_injective Int.cast_injective
  have i : ∀ n n', n + n' = 0 → B n * B n' = 1 := fun n n' h => inj (by
    rw [map_mul, e, e, map_one]
    exact e2_product_one property_N a (funext fun j => by
      rw [Pi.add_apply, ← mul_add, ← Int.cast_add, show n j + n' j = 0 from congrFun h j]; simp))
  have m : ∀ n, ∀ x ∈ D.X, (B n).map (Int.cast : ℤ → ℝ) *ᵥ x ∈ D.X := fun n x hx => by
    obtain ⟨y, t⟩ := a.pos (fun j => 2 * M * n j) (fun j => by simp) x hx
    have t' : is_fixed_point_condition D (((B n).map (Int.cast : ℤ → ℝ)).map ofReal) x y := by
      rw [show ((B n).map (Int.cast : ℤ → ℝ)).map ofReal = _ from e n]; exact t
    exact real_inverse_unique t' ▸ t.1
  have ia : preserves_structure D.L D.y₀ ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩ := ⟨fun x => inj (by
    rw [map_mul, map_mul, ← ad_int_cast_ring_hom_map, ← ad_int_cast_ring_hom_map, e, (e2_is_unit property_N a _).2, ← e]
    congr 2; exact funext fun i => (RingHom.map_mulVec (Int.castRingHom ℂ) (B n) x i).symm),
    Set.Subset.antisymm (Set.image_subset_iff.2 (m n)) fun x hx => ⟨_, m (-n) x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (L.gl_int_to_matrix_R_inv (R := ℝ) ⟨B n, B (-n), i _ _ (add_neg_cancel n), i _ _ (neg_add_cancel n)⟩).1).trans (one_mulVec x))⟩⟩
  exact ⟨_, Subgroup.subset_closure ⟨ia, fun i j => by
    simp only [hB, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, ia, e n⟩
variable (cn : image_density_property)
include cn
theorem norm_identity_upper_half_plane {z : Fin a.m → ℂ} (hx : x ∈ D.X) (t : D.structure_morphism_data (a.cone_vector z) x y) :
    inner_product_of_Z_up D y * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ^ 2 = ‖D.twisted_determinant (proj_second_component D x * D.e2 (a.cone_vector (-star z + z))) x‖ := by
  have e : (D.e2 (a.cone_vector z)).map star = D.e2 (a.cone_vector (star z)) := by
    have e1 : (starRingEnd ℂ).mapMatrix (ad D.L ℂ (a.cone_vector z)) = ad D.L ℂ (a.cone_vector (star z)) := by
      ext i j; simp [ad, data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Matrix.sum_apply]
    change (starRingEnd ℂ).mapMatrix _ = _
    rw [data_bundle_almost_complex_lattice_automorphic.e2, data_bundle_almost_complex_lattice_automorphic.e2, map_add, map_add, map_one, ← e1, ← map_pow]
    congr 1; ext i j; simp [map_ofNat]
  rw [((cn D).1 _ (e2_is_unit property_N a z) x hx y t).2.2, e, inv_eq_right_inv (e2_product_one property_N a (add_neg_cancel _)), (property_N D).2.1, mul_assoc]
theorem low {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im) (hx : x ∈ D.X) (t : D.structure_morphism_data (a.cone_vector z) x y) :
    inner_product_of_Z_up D x ≤ inner_product_of_Z_up D y * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ^ 2 := by
  obtain ⟨p, hp⟩ := poly_eval_comp a (proj_second_component D x) (fun j => (2 * (z j).im : ℝ)) x
  obtain ⟨c1, -, -, c2, C, c, abs_le_one_cases, -⟩ := cn D
  have := mono p fun ζ h => by
    obtain ⟨y, t⟩ := a.pos (ζ • fun j => ((2 * (z j).im : ℝ) : ℂ)) (fun j => by
      rw [Pi.smul_apply, smul_eq_mul, im_mul_ofReal]; exact mul_nonneg h (mul_nonneg zero_le_two (hz j))) x hx
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := c1 _ (e2_is_unit property_N a _) x hx y t
    rw [hp, k_leq_R_bound]
    refine mul_ne_zero (fun c => ?_) bound_iterated
    by_cases e : x = y
    · subst e; exact (abs_le_one_cases x hx).1.ne' (by rw [inner_product_of_Z_up, c, norm_zero])
    · exact (mul_pos (abs_le_one_cases x hx).1 (abs_le_one_cases y t.1).1).not_gt (by simpa [c] using c2 x hx y t.1 e)
  rwa [hp, hp, zero_smul, show a.cone_vector 0 = 0 by simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector], e2_at_zero_is_one, mul_one,
    show (I • fun j => ((2 * (z j).im : ℝ) : ℂ)) = -star z + z by
      ext j; apply Complex.ext <;> simp [two_mul], ← norm_identity_upper_half_plane property_N a cn hx t] at this
omit property_N in
theorem e2_norm_polynomial_bound : ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ z, ∀ x ∈ D.X, ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ≤ B * (1 + ‖z‖) ^ b := by
  obtain ⟨C, c, abs_le_one_cases, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (abs_le_one_cases _ zero_mem_V).2.2.2.2
  have k : is_polynomial_function_analytic_geometry_and_lie_algebra (grw (fun p : (Fin a.m → ℂ) × D.X => 1 + ‖p.1‖) fun p => by simp) Prod.fst := fun j =>
    ⟨1, 1, zero_le_one, fun p => by linarith [norm_le_pi_norm p.1 j]⟩
  obtain ⟨B, b, e_base_sequence, hB⟩ := family_in_subalgebra ((is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (D := D) (k.cluster_set_def fun j i => (a.N j i : ℂ))).mul
    (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (v := fun p => D.co D.y₀ p.2.1) fun j => ⟨C, 0, C0, fun p => by
      linarith [norm_le_pi_norm (D.co D.y₀ p.2.1) j, (abs_le_one_cases _ p.2.2).2.2.2.2]⟩)) D.y₀
  exact ⟨B, b, e_base_sequence, fun z x hx => by rw [shift_identity_analytic_inverse_branch]; exact hB (z, ⟨x, hx⟩)⟩
theorem grow_function {f : vec_2 D.n ℝ → ℂ} (hf : f ∈ D.tempered_analytic_functions) (k : ℕ) (R : ℝ) : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x ∈ D.X, ‖x‖ ≤ R →
    ∀ z y, (∀ j, 0 ≤ (z j).im) → D.structure_morphism_data (a.cone_vector z) x y → ‖f y / D.twisted_determinant (D.e2 (a.cone_vector z)) x ^ k‖ ≤ C * (1 + ‖z‖) ^ c := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, c, abs_le_one_cases, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (abs_le_one_cases _ zero_mem_V).2.2.2.2
  obtain ⟨B, b, e_base_sequence, hB⟩ := e2_norm_polynomial_bound a cn
  obtain ⟨T, hT⟩ : ∃ T, T = C * (1 + |R|) ^ c := ⟨_, rfl⟩
  have spec_condition_a : 0 ≤ T := by rw [hT]; positivity
  refine ⟨|A| * (1 + T * C * B ^ 2) ^ e * T ^ k, b * 2 * e, by positivity, fun x hx hR z y hz t => ?_⟩
  have h1 := low property_N a cn hz hx t
  have h2 := hB z x hx
  obtain ⟨x1, c0_prime_bound, -, n0_times_c0_cubed_bound, -⟩ := abs_le_one_cases x hx
  obtain ⟨one_le_y_x, y2, h_zero_set_cover, -⟩ := abs_le_one_cases y t.1
  have h3 : 1 ≤ T * inner_product_of_Z_up D x := n0_times_c0_cubed_bound.trans (by rw [hT]; gcongr; exact hR.trans (le_abs_self R))
  have h0 := hA y t.1
  have ring_int_embedding := norm_nonneg (D.twisted_determinant (D.e2 (a.cone_vector z)) x)
  rw [norm_div, norm_pow]
  generalize ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ = j at h1 h2 ring_int_embedding
  have h4 : 1 ≤ T * (inner_product_of_Z_up D y * j ^ 2) := h3.trans (mul_le_mul_of_nonneg_left h1 spec_condition_a)
  have T1 : 1 ≤ T := h3.trans (mul_le_of_le_one_right spec_condition_a c0_prime_bound)
  have h5 : 1 ≤ T * j := by
    refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
    have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg j) y2) spec_condition_a
    nlinarith [mul_le_mul_of_nonneg_right T1 (mul_nonneg spec_condition_a (sq_nonneg j))]
  have v1 : 1 ≤ (1 + ‖z‖) ^ (b * 2) := one_le_pow₀ (by simp)
  have reduction_coordinate_height_dichotomy : 1 + ‖y‖ ≤ (1 + T * C * B ^ 2) * (1 + ‖z‖) ^ (b * 2) := by
    have s1 := mul_le_mul_of_nonneg_left h4 (norm_nonneg y)
    have s2 := mul_le_mul_of_nonneg_left h_zero_set_cover (mul_nonneg spec_condition_a (sq_nonneg j))
    have cancellation_mod_three := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ring_int_embedding h2 2) (mul_nonneg spec_condition_a C0)
    rw [mul_pow, ← pow_mul] at cancellation_mod_three
    linarith
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (h0.trans ((mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) reduction_coordinate_height_dichotomy e) (by positivity) (abs_nonneg A)).trans
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k) h5)).trans_eq ?_)))
  rw [mul_pow, mul_pow, ← pow_mul]; ring

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y
