import Proofs.conjugate_derivation_pullback
import Proofs.star_action_orthogonality
import Proofs.derivation_matrix_leibniz
import Proofs.galois_descent_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open matrix_degree_bounded (le_pow_base_bound)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data)
open group_action_analytic_solution.polynomial_data_structure (X_subset_of_L)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n N : ℕ} {c : derivation_basis_structure μ n} {y : vec_2 D.n ℝ} {ι κ κ' : Type}
local notation "matrix_M_is_positive" => algebraMap ℂ (main_structure_frame_derivation_lift.M μ)

variable (μ y) in
def matrix_entrywise_approximation (S : Matrix ι κ μ.M) (S' : Matrix ι κ ℂ) : Prop := ∀ i j, set_indicator_representation μ y (S i j) (S' i j)
section
variable (hy : y ∈ D.X)
include hy
theorem matrix_entrywise_approximation.mul [Fintype κ] {S : Matrix ι κ μ.M} {S'} {T : Matrix κ κ' μ.M} {T'} (h : matrix_entrywise_approximation μ y S S') (h' : matrix_entrywise_approximation μ y T T') :
    matrix_entrywise_approximation μ y (S * T) (S' * T') := fun i j => set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun k => (h i k).mul hy (h' k j)) univ
theorem matrix_entrywise_approximation.const (S : Matrix ι κ ℂ) : matrix_entrywise_approximation μ y (S.map matrix_M_is_positive) S := fun i j => set_indicator_representation.const hy (S i j)
theorem set_indicator_representation.dot_product [Fintype κ] {u v : κ → μ.M} {u' v'} (h : ∀ i, set_indicator_representation μ y (u i) (u' i)) (h' : ∀ i, set_indicator_representation μ y (v i) (v' i)) :
    set_indicator_representation μ y (u ⬝ᵥ v) (u' ⬝ᵥ v') := set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun k => (h k).mul hy (h' k)) univ
theorem set_indicator_representation.int (z : ℤ) : set_indicator_representation μ y z z := (congrArg (set_indicator_representation μ y · _) (map_intCast matrix_M_is_positive z)).mp (set_indicator_representation.const hy _)
theorem matrix_entrywise_approximation.det {S : sq_matrix N μ.M} {S'} (h : matrix_entrywise_approximation μ y S S') : set_indicator_representation μ y S.det S'.det := by
  rw [det_apply', det_apply']
  exact set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun σ => (set_indicator_representation.int hy _).mul hy (set_indicator_representation.height_prod_le hy (fun i => h _ _) univ)) univ
theorem matrix_entrywise_approximation.ad_equivariance {s : Fin N → sq_matrix N μ.M} {s'} (h : ∀ i, matrix_entrywise_approximation μ y (s i) (s' i)) {u u'} (h' : ∀ i, set_indicator_representation μ y (u i) (u' i)) :
    matrix_entrywise_approximation μ y (ad_equivariance s u) (ad_equivariance s' u') := fun i j => by
  rw [evaluation_subspace.ad_equivariance, evaluation_subspace.ad_equivariance, Matrix.sum_apply, Matrix.sum_apply]
  exact set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun k => (h' k).mul hy (h k i j)) univ
theorem matrix_entrywise_approximation.one_2 : matrix_entrywise_approximation μ y (1 : sq_matrix N μ.M) 1 := (congrArg (matrix_entrywise_approximation μ y · 1) (Matrix.map_one _ (map_zero matrix_M_is_positive) (map_one matrix_M_is_positive))).mp (.const hy 1)
theorem matrix_entrywise_approximation.action_preserves_membership {S : sq_matrix N μ.M} {S'} (h : matrix_entrywise_approximation μ y S S') (d : S'.det ≠ 0) : IsUnit S.det ∧ matrix_entrywise_approximation μ y S⁻¹ S'⁻¹ := by
  have e := h.det hy
  have u : IsUnit S.det := Ne.isUnit fun z => d (e.2.symm.trans (z ▸ (set_indicator_representation.integrable_zero_2 hy).2))
  have m := inv_mem' (μ.O y).toSubring (mul_nonsing_inv S u) (fun i j => (h i j).1)
    (((μ.hom y hy).2.2.2 _ e.1).1 (e.2.trans_ne d))
  have := h.mul hy (T' := S⁻¹.map (μ.val y)) fun i j => ⟨m i j, rfl⟩
  rw [mul_nonsing_inv S u] at this
  rw [inv_eq_right_inv (Matrix.ext fun i j => (this i j).2.symm.trans (matrix_entrywise_approximation.one_2 hy i j).2)]
  exact ⟨u, fun i j => ⟨m i j, rfl⟩⟩
theorem eval_separates_points {a a' : μ.M} (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, set_indicator_representation μ x a z ∧ set_indicator_representation μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, set_indicator_representation μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.neg_2 m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
theorem open_set_eventually_nearby [Finite ι] {a : ι → μ.M} (h : ∀ i, a i ∈ μ.O y) : ∀ᶠ x in 𝓝[D.X] y, ∀ i, a i ∈ μ.O x :=
  eventually_all.2 fun i => ((μ.hom y hy).2.2.2 _ (h i)).2.2.1
theorem embed_single_slice : ∃ S : sq_matrix D.n μ.M, ∀ x ∈ D.X, matrix_entrywise_approximation μ x S (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E D x) := by
  refine ⟨1 + ad D.L μ.M (K.B.map matrix_M_is_positive *ᵥ μ.v) + matrix_M_is_positive 2⁻¹ • (ad D.L μ.M (K.B.map matrix_M_is_positive *ᵥ μ.v) * ad D.L μ.M (K.B.map matrix_M_is_positive *ᵥ μ.v)),
    fun x m i j => ?_⟩
  have Z : matrix_entrywise_approximation μ x (ad D.L μ.M (K.B.map matrix_M_is_positive *ᵥ μ.v)) (ad D.L ℂ (K.B *ᵥ K.cd x)) :=
    matrix_entrywise_approximation.ad_equivariance m (fun k i j => set_indicator_representation.int m _) fun k => set_indicator_representation.dot_product m (matrix_entrywise_approximation.const m K.B k) (μ.hom x m).2.1
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E, ← (K.bij.2 x m).2.2, data_bundle_almost_complex_lattice_automorphic.e2, sq]
  exact ((matrix_entrywise_approximation.one_2 m i j).add m (Z i j)).add m ((set_indicator_representation.const m _).mul m (Z.mul m Z i j))
end
theorem finite_index_covering_point [Fintype ι] (a : ι → μ.M) : ∃ y ∈ D.X, ∀ i, a i ∈ μ.O y := by
  choose b bound_iterated k_leq_R_bound card_le_two_pow_T using fun i => (μ.hom _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).2.2.1 (a i)
  obtain ⟨x, p, m, q, r⟩ := ((not_eventually.1 (mt ((μ.hom _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).2.2.2 _ (prod_mem fun i (_ : i ∈ univ) => bound_iterated i)).2.2.2.2.1
    (prod_ne_zero_iff.2 fun i _ => k_leq_R_bound i))).and_eventually (.and self_mem_nhdsWithin
      ((open_set_eventually_nearby matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V bound_iterated).and (open_set_eventually_nearby matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V card_le_two_pow_T)))).exists
  refine ⟨x, m, fun i => inv_mul_cancel_left₀ (k_leq_R_bound i) (a i) ▸ mul_mem (((μ.hom x m).2.2.2 _ (q i)).1 fun z => p ?_) (r i)⟩
  exact (set_indicator_representation.height_prod_le m (fun i => ⟨q i, rfl⟩) univ).2.trans (prod_eq_zero (mem_univ i) z)
theorem separation_by_open_sets {a a' : μ.M} (h : ∀ y ∈ D.X, a ∈ μ.O y → set_indicator_representation μ y a' (μ.val y a)) : a = a' :=
  let ⟨y, m, p⟩ := finite_index_covering_point fun _ : Unit => a
  eval_separates_points m (((open_set_eventually_nearby m p).and self_mem_nhdsWithin).mono fun x q => ⟨_, ⟨q.1 (), rfl⟩, h x q.2 (q.1 ())⟩)
theorem automorphism_agrees_on_element {α : sq_matrix D.n ℚ} {π π' : μ.M ≃ₐ[ℂ] μ.M} (p : μ.coprime_polynomial_existence α π) (p' : μ.coprime_polynomial_existence α π') (a : μ.M) : π a = π' a :=
  separation_by_open_sets fun y m o => have o' := ((p' a).2 y m).1.2 (((p a).2 y m).1.1 o)
    ⟨o', (((p' a).2 y m).2 o').trans (((p a).2 y m).2 o).symm⟩
theorem automorphism_row_dot_product_identity {α : sq_matrix D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M} (u : IsUnit (le_pow_base_bound α).det) (p : μ.coprime_polynomial_existence α π) (h : ∀ b, π (c.t b) = c.t b)
    (w : List (Fin n)) (b : Fin n) : (π ∘ c.row w b) ᵥ* (le_pow_base_bound α).map matrix_M_is_positive = c.row w b := by
  have e : (pull c u p).δ = c.δ := funext fun j => Derivation.ext fun a => by
    rw [delta_basis_expansion c]
    simp [fun i => (congrArg ((pull c u p).δ j) (h i)).symm.trans ((pull c u p).dt j i)]
  rw [← pull_row_formula c u p]
  exact funext fun k => by rw [derivation_basis_structure.row, e]; exact congrArg (fun z => w.foldr _ (μ.ξ _ z)) (h b)
theorem ring_hom_row_dot_product_identity {A : Type} [CommRing A] {P : subspace_data_structure A N n} {φ : A →+* μ.M} {𝓔} (h : Real c P φ 𝓔) (w : List (Fin n)) (b : Fin n) :
    (φ ∘ P.cons_vector w b) ᵥ* 𝓔 = c.row w b := by
  induction w with
  | nil => exact (h.co b).2.2.1
  | cons i w ih =>
    refine Eq.trans ?_ ((derivation_vec_mul_product_rule ((c.δ i).restrictScalars ℤ) _ 𝓔).symm.trans (congrArg (c.δ i ∘ ·) ih))
    rw [show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (h.co i).2.2.2, ← vecMul_vecMul, ← add_vecMul]
    exact congrArg (· ᵥ* 𝓔) (funext fun k => (map_add φ _ _).trans (congrArg₂ _ ((h.co i).2.1 _) (φ.map_vecMul _ _ k)))
theorem full_rank_right_inverse_exists {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) F, E * X = 1 := by
  obtain ⟨g, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun F).symm))
  exact ⟨LinearMap.toMatrix' g, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e x⟩
theorem right_inverse_implies_full_rank {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (h : E * X = 1) : E.rank = N :=
  le_antisymm (rank_le_height E) ((show N = (E * X).rank by rw [h, rank_one, Fintype.card_fin]).trans_le (rank_mul_le_left _ _))

theorem existence_special_eigenvector (property_N : almost_complex_lattice_automorphic.N.structural_axioms) (cons_vector_def : frame_orthogonality_property) (r : c.structure_morphism y) {z : vec_2 D.n ℂ} (h0 : ∀ b, (μ.val y ∘ c.row [] b) ⬝ᵥ z = 0)
    (h1 : ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ z = if i = b then -1 else 0) : ∃ p, D.embed_right_real y *ᵥ p = I • p ∧ ad D.L ℂ (-p) ^ 3 = 0 ∧
      almost_complex_lattice_automorphic.N.is_good_transform D (D.e2 (-p)) ∧ D.e2 (-p) *ᵥ (-I • unit_conjugate y) = -I • unit_conjugate y + p ∧ power_bound_property D (z - (-I • unit_conjugate y + p)) := by
  obtain ⟨k, v⟩ := (cons_vector_def D K μ n c).2 y r
  have e := group_action_analytic_solution.polynomial_data_structure.J_eigenvalue (X_subset_of_L r.1) (z - -I • unit_conjugate y)
  have y0_in_domain_X : D.embed_right_real y *ᵥ unit_conjugate y = 0 := funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_antisymmetric_simultaneous_diagonalization_lie (unit_conjugate y) (unit_conjugate y)) k)
  have q := (k (z - -I • unit_conjugate y)).2.1.1 fun w b l => match w, l with
    | [], _ => by
      rw [dotProduct_sub, h0, dotProduct_smul, (k _).1.2 (by simp [group_action_analytic_solution.polynomial_data_structure.pm_commutes_with_group_action, y0_in_domain_X]) [] b le_rfl, smul_zero, sub_zero]
    | [i], _ => by rw [dotProduct_sub, h1, dotProduct_smul, v]; split_ifs <;> simp
  generalize D.filter_add_step y *ᵥ (z - -I • unit_conjugate y) = p at e q
  have e' : D.embed_right_real y *ᵥ -p = I • -p := by rw [mulVec_neg, e, smul_neg]
  have abs_le_one_cases : ad D.L ℂ (-p) ^ 3 = 0 := ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact group_action_analytic_solution.polynomial_data_structure.W_cubed_zero (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (group_action_analytic_solution.polynomial_data_structure.uniform_ball (X_subset_of_L r.1)) (group_action_analytic_solution.polynomial_data_structure.shift e') x
  have a : ad D.L ℂ (-p) *ᵥ (-I • unit_conjugate y) = p := by
    rw [mulVec_smul, ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℂ (unit_conjugate y) *ᵥ -p = _ from e', neg_smul_neg, smul_smul, I_mul_I, neg_smul_neg, one_smul]
  refine ⟨p, e, abs_le_one_cases, (property_N D).1 _ abs_le_one_cases, ?_, by rwa [← sub_sub]⟩
  rw [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a, ad_negation_simultaneous_diagonalization_lie, neg_mulVec,
    show ad D.L ℂ p *ᵥ p = 0 from funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (ad_antisymmetric_simultaneous_diagonalization_lie p p) k), neg_zero, smul_zero,
    add_zero]

variable {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ψ : T.F →+* μ.M} (span_of_algebra_map_image : frame_ring_homomorphism_structure μ o m ψ) {x : T.X}
theorem local_inclusion_map_is_injective_graded_algebra_evaluation_complex : Function.Injective T.ι := IsFractionRing.injective _ _
theorem ext_iota_commutes (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem graded_component_zero_of_algebra_map (c : algebraic_closure_Q_in_C) : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R c) := fun s x => by simp
theorem z_in_gamma_invariant (i : m.κ) : m.z i ∈ T.span_implies m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem group_element_matrix_unit_determinant (g : T.G) : IsUnit (le_pow_base_bound (o.mat g)).det := isUnit_det_of_right_inverse (B := le_pow_base_bound (o.mat g⁻¹))
  ((Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one]; simp))
theorem fixes_f_under_conj {g : T.G} {π} (p : rho_structure g π) (h : g ∈ m.Γ) {a z} (v : Val m.Γ x a z) : π a = a := by
  obtain ⟨j, f, f1, f', f2, -, -, z0, e, -⟩ := v
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) e
  rw [map_mul, ext_iota_commutes, ext_iota_commutes, ← p] at this
  exact T.φ.injective (mul_right_cancel₀ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 fun z => z0 (by rw [z, map_zero]))
    (((congrArg (fun s => _ * T.ι s) (f2 _ (inv_mem h)).symm).trans this).trans ((congrArg _ (f1 _ (inv_mem h))).trans e.symm)))
theorem valuation_extension_exists_evaluation_lift_propagation (a : local_chart_structure_nonvanishing_interpolation m n) (h : a.monotone_predicate_le x) (b : Fin n) : ∃ z, Val m.Γ x (a.t b) z :=
  have z0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨_, 1, _, z_in_gamma_invariant _, _, z_in_gamma_invariant _, m.integer_matrix_one _, m.integer_matrix_one _, z0, by
    rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 fun z => z0 (by rw [z, map_zero]))], div_mul_cancel₀ _ z0⟩
include span_of_algebra_map_image
theorem galois_fixes_psi_image (va : main_axiom_system) {g : T.G} (h : g ∈ m.Γ) {π} (p : μ.coprime_polynomial_existence (o.mat g) π) {a z} (v : Val m.Γ x a z) : π (ψ a) = ψ a := by
  obtain ⟨π₀, q, -⟩ := (va T).2.1 g
  obtain ⟨π', p1, p2⟩ := span_of_algebra_map_image.pull g π₀ q
  rw [automorphism_agrees_on_element p p1, ← p2, fixes_f_under_conj q h v]
variable {L : Subring T.F} (hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z)
include hL
theorem L_mem_WL (f : L) : ψ f ∈ μ.O (o.pr x) := let ⟨_, h⟩ := (hL _).1 f.2; ((span_of_algebra_map_image.val _ _ _).1 (val_monotone_subgroup h)).1
theorem inverse_in_L_when_nonzero (va : main_axiom_system) (f : L) (h : μ.val (o.pr x) (ψ f) ≠ 0) : f.1⁻¹ ∈ L := by
  obtain ⟨L', ε, a, b⟩ := (va T).1 m.Γ x
  obtain ⟨z, v⟩ := (hL _).1 f.2
  obtain ⟨p, e⟩ := (a _ _).1 v
  exact (hL _).2 ⟨_, (a _ _).2 ⟨b ⟨_, p⟩ (e.trans_ne (((span_of_algebra_map_image.val _ _ _).1 (val_monotone_subgroup v)).2 ▸ h)), rfl⟩⟩
theorem three_term_max_bound [Fintype κ] (a : κ → μ.M) (h : ∀ j, a j ∈ μ.O (o.pr x) ∧ ∀ γ ∈ m.Γ, ∀ π, μ.coprime_polynomial_existence (o.mat γ) π → π (a j) = a j) :
    ∃ (k : ℕ) (z : Fin k → ℂ) (g : Fin k → L) (f : Fin k → κ → L), LinearIndependent algebraic_closure_Q_in_C z ∧
      (∃ i, μ.val (o.pr x) (ψ (g i)) ≠ 0) ∧ ∀ j, a j * ∑ i, z i • ψ (g i) = ∑ i, z i • ψ (f i j) := by
  classical
  have hy : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
  have C_times_plus_T_pow : Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) = (Algebra.adjoin ℂ (L.map ψ : Set μ.M)).toSubmodule := by
    rw [Algebra.adjoin_eq_span, ← Set.ext hL]
    exact congrArg (fun s : Submonoid μ.M => Submodule.span ℂ (s : Set μ.M)) (Submonoid.closure_eq (L.map ψ).toSubmonoid).symm
  choose g g1 g2 eta2_over_eta3_cubed using fun j => span_of_algebra_map_image.inv x (a j) (h j).1 (h j).2
  have go : ∀ j, g j ∈ μ.O (o.pr x) := fun j => (Submodule.span_le (p := (μ.O _).toSubmodule)).2
    (by rintro _ ⟨f, p, rfl⟩; exact L_mem_WL span_of_algebra_map_image hL ⟨f, (hL f).2 p⟩) (g1 j)
  have s : ∀ j : Option κ, j.elim 1 a * ∏ i, g i ∈ Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) := fun j => by
    rw [C_times_plus_T_pow] at g1 eta2_over_eta3_cubed ⊢
    cases j with
    | none => exact Subalgebra.mul_mem _ (one_mem _) (Subalgebra.prod_mem _ fun i _ => g1 i)
    | some j =>
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
      exact Subalgebra.mul_mem _ (eta2_over_eta3_cubed j) (Subalgebra.prod_mem _ fun i _ => g1 i)
  choose r cf v e using fun j => Submodule.mem_span_set'.1 (s j)
  choose f f1 f2 using fun j l => (v j l).2
  have ring_hom_agreement_on_vanishing_elements : ∀ q : algebraic_closure_Q_in_C, ∃ f : L, ψ f = matrix_M_is_positive q := fun q => by
    obtain ⟨f, p⟩ := (T.range_characterization_of_embedding _).2 ⟨0, algebraMap algebraic_closure_Q_in_C _ q, algebraMap algebraic_closure_Q_in_C _ 1, graded_component_zero_of_algebra_map _, graded_component_zero_of_algebra_map _, rfl⟩
    have : ∀ x, Val m.Γ x f q := fun x => ⟨0, _, fun g _ => (T.ρ g).commutes q, _, fun g _ => (T.ρ g).commutes 1, graded_component_zero_of_algebra_map _,
      graded_component_zero_of_algebra_map _, by simp, by simp [p], by simp⟩
    refine ⟨⟨f, (hL f).2 ⟨_, this x⟩⟩, (separation_by_open_sets fun y p _ => ?_).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge p
    exact (set_indicator_representation.const (μ := μ) p _).2.symm ▸ (span_of_algebra_map_image.val _ _ _).1 (val_monotone_subgroup (this x))
  choose u hu using ring_hom_agreement_on_vanishing_elements
  let W := Submodule.span algebraic_closure_Q_in_C (Set.range fun p : Σ j, Fin (r j) => cf p.1 p.2)
  have : Module.Finite algebraic_closure_Q_in_C W := .span_of_finite _ (Set.finite_range _)
  let β := Module.finBasis algebraic_closure_Q_in_C W
  have q : ∀ j, j.elim 1 a * ∏ i, g i = ∑ i, (β i).1 • ψ (∑ l, u (β.repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩ i) *
      ⟨f j l, (hL _).2 (f1 j l)⟩ : L) := fun j => by
    simp only [← e, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, map_sum, map_mul, hu, f2, smul_sum, ← Algebra.smul_def,
      smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul]
    refine congrArg (· • _) ((congrArg Subtype.val (β.sum_repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩)).symm.trans ?_)
    rw [AddSubmonoidClass.coe_finset_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, _, _, fun i j => _, β.linearIndependent.map' W.subtype W.ker_subtype, not_forall.1 fun z => ?_,
    fun j => (congrArg _ ((q none).symm.trans (one_mul _))).trans (q (some j))⟩
  refine prod_ne_zero_iff.2 (fun i _ => g2 i) ((set_indicator_representation.height_prod_le hy (fun i => ⟨go i, rfl⟩) univ).2.symm.trans ?_)
  rw [← one_mul (∏ i, g i), show 1 * ∏ i, g i = _ from q none]
  simpa using (set_indicator_representation.height_sum_le_bounded_arithmetic_instances_3 hy (fun i => set_indicator_representation.smul hy (β i).1 ⟨L_mem_WL span_of_algebra_map_image hL _, z i⟩) univ).2

end almost_complex_lattice_automorphic.evaluation_subspace.P
