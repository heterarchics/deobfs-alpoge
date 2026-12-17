import Proofs.polynomial_closure_idempotent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module almost_complex_lattice_automorphic.transfer_structure_congruence
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open E (vector_field_and_frame_conditions rep_pair_admissibility approx_pair_polynomial_approximation_bounds_2 theta_linear_map submodule_extension_structure)
open W (theta_functoriality integrality_conditions_main)
variable {n m r : ℕ} {L : structure_alt_jac n} {D₀ D : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D₀ D} {K : Type} [Field K]
variable (L K) in
def height_inv_real_le_two : Subalgebra K (sq_matrix n K) := Subalgebra.centralizer K (compose_single L K)
theorem mem_congruent_subgroup_iff_approx {g : sq_matrix n K} : g ∈ height_inv_real_le_two L K ↔ ∀ X ∈ compose_single L K, g * X = X * g :=
  (Subalgebra.mem_centralizer_iff K).trans (forall₂_congr fun _ _ => eq_comm)
theorem ad_map_in_centralizer (x : vec_2 n K) : ad L K x ∈ height_inv_real_le_two L K := mem_congruent_subgroup_iff_approx.2 fun _ c => (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c x).symm
theorem congruent_subgroup_inv_closed {g g' : sq_matrix n K} (h : g ∈ height_inv_real_le_two L K) (i : g * g' = 1) : g' ∈ height_inv_real_le_two L K := mem_congruent_subgroup_iff_approx.2 fun X c => by
  rw [← mul_one (g' * X), ← i, ← mul_assoc, mul_assoc g', ← mem_congruent_subgroup_iff_approx.1 h X c, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
variable [CharZero K]
theorem centralizer_map_ring_hom {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {g : sq_matrix n K} (h : g ∈ height_inv_real_le_two L K) : g.map f ∈ height_inv_real_le_two L K' :=
  mem_congruent_subgroup_iff_approx.2 fun _ => commute_with_rational_scalars_implies_commute_with_field fun ω w => by rw [← rational_matrix_map_field_hom f, ← Matrix.map_mul, ← Matrix.map_mul, mem_congruent_subgroup_iff_approx.1 h _ (rational_centralizer_maps_to_R w)]
theorem centralizer_scalar_extension {g : sq_matrix n ℚ} (h : g ∈ height_inv_real_le_two L ℚ) : map_int_poly_to_rat K g ∈ height_inv_real_le_two L K := centralizer_map_ring_hom (Rat.castHom K) h
theorem centralizer_iff_padic_condition {l : ℕ} [Fact l.Prime] {g : sq_matrix D.n ℚ_[l]} : linear_constraints D g ↔ g ∈ height_inv_real_le_two D.L ℚ_[l] :=
  ⟨fun h => mem_congruent_subgroup_iff_approx.2 fun _ => commute_with_rational_scalars_implies_commute_with_field fun ω w => h ω (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w), fun h _ w => mem_congruent_subgroup_iff_approx.1 h _ (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w))⟩
theorem centralizer_iff_commute_with_W {g : sq_matrix D.n ℚ} : g ∈ height_inv_real_le_two D.L ℚ ↔ ∀ ω ∈ W.commutant_of_lie_element D, g * ω = ω * g := mem_congruent_subgroup_iff_approx.trans (forall_congr' fun _ => mem_centralizer_iff_commute_eigenspace_valuation_conjugation.imp .rfl)
theorem matrix_vector_product_trivial_kernel {J} (p : J ∈ special_mu_set L) {v : vec_2 n K} (h : ∀ i, Pi.single i 1 ⬝ᵥ transpose_relation L K *ᵥ v = 0) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (M_nonsingular p) (funext fun i => by simpa using h i)
variable (ι K) in
def transition_matrix_e7_padic_matrix_and_dense_action : algebraic_structure_data_centralizer_adjoin_approximation D₀.n D.n K := (transpose_relation D₀.L K)⁻¹ * (map_int_poly_to_rat K ι)ᵀ * transpose_relation D.L K
theorem transition_matrix_dot_product_identity (a v) : a ⬝ᵥ transpose_relation D₀.L K *ᵥ transition_matrix_e7_padic_matrix_and_dense_action ι K *ᵥ v = (map_int_poly_to_rat K ι *ᵥ a) ⬝ᵥ transpose_relation D.L K *ᵥ v := by
  rw [transition_matrix_e7_padic_matrix_and_dense_action, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (M_nonsingular D₀.mem).isUnit, Matrix.one_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem closure_under_scaling (h : Top.U.intertwines_ad D₀.L D.L ι) {ω} (c : ω ∈ compose_single D.L K) : transition_matrix_e7_padic_matrix_and_dense_action ι K * ω * map_int_poly_to_rat K ι ∈ compose_single D₀.L K :=
  mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => ext_iff_mulVec.2 fun b => sub_eq_zero.1 (matrix_vector_product_trivial_kernel D₀.mem fun i => by
    simp only [← mulVec_mulVec]
    rw [mulVec_sub, dotProduct_sub, transition_matrix_dot_product_identity, (h.bounded_of_le K).commutator_x, ad_commutes_with_embed c, ← neg_neg (_ ⬝ᵥ _ *ᵥ ad D₀.L K x *ᵥ _), ← ad_skew_orthogonality, transition_matrix_dot_product_identity,
      (h.bounded_of_le K).commutator_x, ad_skew_orthogonality, neg_neg, sub_self])
structure transfer_data_e7_padic_matrix_and_dense_action (ι : compatible_embedding_structure D₀ D) where
  m : Fin D.n → ℕ
  O : ∀ j, Fin (m j) → sq_matrix D.n ℤ
  x : ∀ j, Fin (m j) → vec_2 D₀.n ℤ
  J : algebraic_structure_data_centralizer_adjoin_approximation D.n D₀.n ℤ
  j : transfer_structure_congruence.map_int_to_rat J = ι
  o : ∀ j k, transfer_structure_congruence.map_int_to_rat (O j k) ∈ compose_single D.L ℚ
  one : ∀ j, ∑ k, (O j k * J) *ᵥ x j k = Pi.single j 1
  log_house : Top.U.intertwines_ad D₀.L D.L ι
theorem integral_implies_rational {z : sq_matrix D.n ℤ} (h : E.commutant_of_lie_element D ⊤ z) : transfer_structure_congruence.map_int_to_rat z ∈ compose_single D.L ℚ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun y => by
  have e : ∀ i, transfer_structure_congruence.map_int_to_rat z * ad_linear_map_simultaneous_diagonalization_lie D.L ℚ (Pi.single i 1) = ad_linear_map_simultaneous_diagonalization_lie D.L ℚ (Pi.single i 1) * transfer_structure_congruence.map_int_to_rat z := fun i => by
    have := congrArg (·.map (Int.castRingHom ℚ)) (ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans
      (((h (Pi.single i 1) trivial).2 b trivial).trans (mulVec_mulVec _ _ _)))
    simp only [Matrix.map_mul, map_ad_map] at this
    rwa [show Int.castRingHom ℚ ∘ _ = _ from single_map_id i] at this
  rw [ad_eq_linear_map, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem existence_of_transfer_data {X : ℕ} (b : theta_functoriality D₀ D ι 1 X)
    (h : ∀ a, cast_vec_int_to_rat a ∈ Submodule.span ℤ {v | ∃ z x, E.commutant_of_lie_element D ⊤ z ∧ v = frobenius_lift_framework.map_int_to_rat z *ᵥ ι *ᵥ cast_vec_int_to_rat x}) : Nonempty (transfer_data_e7_padic_matrix_and_dense_action ι) := by
  choose m f g e using fun j => Submodule.mem_span_set'.1 (h (Pi.single j 1))
  choose z x c q using fun j k => (g j k).2
  obtain ⟨d, d0, d1, d2⟩ := b.1
  have hj : transfer_structure_congruence.map_int_to_rat (ι.map Rat.num) = ι := Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (d1.antisymm d0 ▸ d2 i j))
  refine ⟨⟨m, z, fun j k => f j k • x j k, _, hj, fun j k => integral_implies_rational (c j k), fun j => embedding_injective_transfer_structure_congruence (Eq.trans ?_ (e j)), b.2.2.1⟩⟩
  refine (map_sum ((Int.castAddHom ℚ).compLeft _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [mulVec_smul, map_zsmul, q, ← mulVec_mulVec]
  exact congrArg _ ((embedding_mul_vec _ _).trans (congrArg _ ((embedding_mul_vec _ _).trans (congrArg (· *ᵥ _) hj))))
namespace transfer_data_e7_padic_matrix_and_dense_action
variable (t : transfer_data_e7_padic_matrix_and_dense_action ι)
def ex (R : Type) [CommRing R] : sq_matrix D₀.n R →ₗ[R] sq_matrix D.n R where
  toFun g := Matrix.of fun i j => (∑ k, (t.O j k * t.J).map (Int.castRingHom R) *ᵥ g *ᵥ (Int.castRingHom R ∘ t.x j k)) i
  map_add' g g' := Matrix.ext fun i j => by simp only [of_apply, add_mulVec, mulVec_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]
  map_smul' c g := Matrix.ext fun i j => by
    simp only [of_apply, smul_mulVec, mulVec_smul, ← Finset.smul_sum, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
theorem ex_base_change {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : sq_matrix D₀.n R) : (t.ex R g).map f = t.ex R' (g.map f) :=
  Matrix.ext fun i j => by simp [ex, mulVec, dotProduct, mul_apply]
theorem ex_norm_bounded {l : ℕ} [Fact l.Prime] (g : sq_matrix D₀.n ℚ_[l]) : ‖t.ex _ g‖ ≤ ‖g‖ := (nat_le_pow_T (norm_nonneg g)).2 fun i j => by
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  iterate 3 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg g) fun _ _ => ?_
  exact (coordinate_cell (IsUltrametricDist.norm_intCast_le_one _ _) _).trans ((fiber_norm_scaling (IsUltrametricDist.norm_intCast_le_one _ _) _).trans
    ((nat_le_pow_T (norm_nonneg g)).1 le_rfl _ _))
theorem vec_single_of_vanishing (g : sq_matrix D₀.n K) (j) : t.ex K g *ᵥ Pi.single j 1 =
    ∑ k, map_int_poly_to_rat K (transfer_structure_congruence.map_int_to_rat (t.O j k)) *ᵥ map_int_poly_to_rat K ι *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) := by
  rw [mulVec_single_one]
  show ∑ k, (t.O j k * t.J).map (Int.castRingHom K) *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_mul, ← mulVec_mulVec, ← congrArg (map_int_poly_to_rat K) t.j]
  have q : ∀ {a b : ℕ} (A : algebraic_structure_data_centralizer_adjoin_approximation a b ℤ), map_int_poly_to_rat K (transfer_structure_congruence.map_int_to_rat A) = A.map (Int.castRingHom K) := fun A => Matrix.ext fun _ _ => Rat.cast_intCast _
  rw [q, q]
theorem exp_of_zero : t.ex K 1 = 1 := Matrix.ext fun i j => by
  have := congrArg (Int.castRingHom K) (congrFun (t.one j) i)
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, one_mulVec, ← ring_hom_map_matVec_mul, Finset.sum_apply, Function.comp_apply, map_sum] at this ⊢
  rw [this, one_apply, Pi.single_apply, apply_ite (Int.castRingHom K), map_one, map_zero]
include t in
theorem top {V : is_symplectic_form D.n K} (h : ∀ ω ∈ compose_single D.L ℚ, ∀ a, map_int_poly_to_rat K ω *ᵥ map_int_poly_to_rat K ι *ᵥ a ∈ V) (v : vec_2 D.n K) : v ∈ V := by
  rw [pi_eq_sum_univ' v]
  refine sum_mem fun j _ => V.smul_mem _ ?_
  rw [← one_mulVec (Pi.single j 1), ← t.exp_of_zero, vec_single_of_vanishing]
  exact sum_mem fun k _ => h _ (t.o j k) _
include t in
theorem inj {A B : algebraic_structure_data_centralizer_adjoin_approximation D.n r K} (h : ∀ ω ∈ compose_single D.L K, transition_matrix_e7_padic_matrix_and_dense_action ι K * ω * A = transition_matrix_e7_padic_matrix_and_dense_action ι K * ω * B) : A = B :=
  ext_iff_mulVec.2 fun v => sub_eq_zero.1 (matrix_vector_product_trivial_kernel D.mem fun i => t.top (V := LinearMap.ker
    ((dotProductBilin K K).flip (transpose_relation D.L K *ᵥ (A *ᵥ v - B *ᵥ v)))) (fun ω w a => show (map_int_poly_to_rat K ω *ᵥ map_int_poly_to_rat K ι *ᵥ a) ⬝ᵥ transpose_relation D.L K *ᵥ (A *ᵥ v - B *ᵥ v) = 0 by
      rw [centralizer_bilinear_form_symmetry (rational_centralizer_maps_to_R w), ← transition_matrix_dot_product_identity, mulVec_mulVec _ (transition_matrix_e7_padic_matrix_and_dense_action ι K), mulVec_sub, mulVec_mulVec, h _ (rational_centralizer_maps_to_R w), mulVec_mulVec, sub_self,
        mulVec_zero, dotProduct_zero]) _)
include t in
theorem is_lift_unique {A B : sq_matrix D.n K} (a : A ∈ height_inv_real_le_two D.L K) (b : B ∈ height_inv_real_le_two D.L K) (e : A * map_int_poly_to_rat K ι = B * map_int_poly_to_rat K ι) : A = B :=
  ext_iff_mulVec.2 (t.top (V := LinearMap.eqLocus A.mulVecLin B.mulVecLin) fun ω w v => show A *ᵥ _ = B *ᵥ _ by
    rw [mulVec_mulVec, mulVec_mulVec _ B, mem_congruent_subgroup_iff_approx.1 a _ (rational_centralizer_maps_to_R w), mem_congruent_subgroup_iff_approx.1 b _ (rational_centralizer_maps_to_R w), ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ A, e, mulVec_mulVec _ B])
variable {g g' : sq_matrix D₀.n K} (h : g ∈ height_inv_real_le_two D₀.L K)
include h
theorem prod_pow_units {ω} (c : ω ∈ compose_single D.L K) : transition_matrix_e7_padic_matrix_and_dense_action ι K * ω * t.ex K g = g * (transition_matrix_e7_padic_matrix_and_dense_action ι K * ω) := ext_of_mulVec_single fun j => by
  conv_rhs => rw [← one_mulVec (Pi.single j 1), ← t.exp_of_zero]
  rw [← mulVec_mulVec, vec_single_of_vanishing, vec_single_of_vanishing, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := mem_congruent_subgroup_iff_approx.1 h _ (closure_under_scaling t.log_house (mul_mem c (rational_centralizer_maps_to_R (t.o j k))))
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_one] at this ⊢
  rw [this]
theorem ex_right_commutes_with : t.ex K g * map_int_poly_to_rat K ι = map_int_poly_to_rat K ι * g := t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.prod_pow_units h c, Matrix.mul_assoc g, mem_congruent_subgroup_iff_approx.1 h _ (closure_under_scaling t.log_house c), Matrix.mul_assoc]
theorem ex_in_integral_set : t.ex K g ∈ height_inv_real_le_two D.L K := mem_congruent_subgroup_iff_approx.2 fun X c' => t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.prod_pow_units h c, ← Matrix.mul_assoc _ X, Matrix.mul_assoc _ ω, t.prod_pow_units h (mul_mem c c')]
  simp only [Matrix.mul_assoc]
theorem ex_eq_ad_exp {A} (a : A ∈ height_inv_real_le_two D.L K) (e : A * map_int_poly_to_rat K ι = map_int_poly_to_rat K ι * g) : t.ex K g = A := t.is_lift_unique (t.ex_in_integral_set h) a ((t.ex_right_commutes_with h).trans e.symm)
theorem ex_mul_of_mem (h' : g' ∈ height_inv_real_le_two D₀.L K) : t.ex K (g * g') = t.ex K g * t.ex K g' :=
  t.ex_eq_ad_exp (mul_mem h h') (mul_mem (t.ex_in_integral_set h) (t.ex_in_integral_set h')) (by
    rw [Matrix.mul_assoc, t.ex_right_commutes_with h', ← Matrix.mul_assoc, t.ex_right_commutes_with h, Matrix.mul_assoc])
omit h in
theorem ex_adj_commutation (x : vec_2 D₀.n K) : t.ex K (ad D₀.L K x) = ad D.L K (map_int_poly_to_rat K ι *ᵥ x) := t.ex_eq_ad_exp (ad_map_in_centralizer x) (ad_map_in_centralizer _) (t.log_house.bounded_of_le K x).symm
theorem ex_preserves (a : parabolic_automorphism_structure D₀.L g) : parabolic_automorphism_structure D.L (t.ex K g) := t.top (V := LinearMap.eqLocus (LinearMap.mulLeft K (t.ex K g) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L K)
  (LinearMap.mulRight K (t.ex K g) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L K ∘ₗ (t.ex K g).mulVecLin)) fun ω w v =>
    show t.ex K g * ad D.L K _ = ad D.L K (t.ex K g *ᵥ _) * t.ex K g by
      have c := rational_centralizer_maps_to_R (R := K) w
      rw [mulVec_mulVec _ (t.ex K g), mem_congruent_subgroup_iff_approx.1 (t.ex_in_integral_set h) _ c, ← mulVec_mulVec, ad_embed_eq_mapMatrix c, ad_embed_eq_mapMatrix c, ← mul_assoc, mem_congruent_subgroup_iff_approx.1 (t.ex_in_integral_set h) _ c,
        mulVec_mulVec, t.ex_right_commutes_with h, ← mulVec_mulVec, mul_assoc, mul_assoc, ← t.ex_adj_commutation, ← t.ex_adj_commutation, ← t.ex_mul_of_mem h (ad_map_in_centralizer _),
        ← t.ex_mul_of_mem (ad_map_in_centralizer _) h, a]
theorem exp_neg_exp_identity (i : g * g' = 1) : t.ex K g * t.ex K g' = 1 := by rw [← t.ex_mul_of_mem h (congruent_subgroup_inv_closed h i), i, exp_of_zero]
omit h
theorem ex_maps_adjoin_to_adjoin {a} (m : g ∈ Algebra.adjoin K {ad D₀.L K a}) : t.ex K g ∈ Algebra.adjoin K {ad D.L K (map_int_poly_to_rat K ι *ᵥ a)} := by
  have l : Algebra.adjoin K {ad D₀.L K a} ≤ height_inv_real_le_two D₀.L K := Algebra.adjoin_le (Set.singleton_subset_iff.2 (ad_map_in_centralizer a))
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ t.ex_adj_commutation a)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, exp_of_zero]; exact Subalgebra.smul_mem _ (one_mem _) c
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [t.ex_mul_of_mem (l u) (l v)]; exact mul_mem p q
theorem ex_preserves_padic {l : ℕ} [Fact l.Prime] {g : sq_matrix D₀.n ℚ_[l]} (h : g ∈ height_inv_real_le_two D₀.L ℚ_[l]) (a : unitary_condition D₀.L g) : unitary_condition D.L (t.ex _ g) :=
  mem_via_pairing (t.ex_preserves h a.1.2) (mul_eq_one_comm.1 (t.exp_neg_exp_identity h (stability_inverse a.1).1)) ((nat_le_pow_T one_pos.le).1 ((t.ex_norm_bounded _).trans
    ((nat_le_pow_T one_pos.le).2 a.2.1))) ((nat_le_pow_T one_pos.le).1 ((t.ex_norm_bounded _).trans ((nat_le_pow_T one_pos.le).2 a.2.2)))
include t in
theorem exists_commute {ω} (w : ω ∈ W.commutant_of_lie_element D₀) : ∃ ω' ∈ W.commutant_of_lie_element D, ι * ω = ω' * ι := by
  have h : ω ∈ height_inv_real_le_two D₀.L ℚ := mem_congruent_subgroup_iff_approx.2 fun X c => centralizer_elements_commute_under_action D₀.mem (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w) c
  refine ⟨t.ex ℚ ω, t.top (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t.ex ℚ ω) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ)
    (LinearMap.mulRight ℚ (t.ex ℚ ω) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ)) fun X c v => show _ * ad D.L ℚ _ = ad D.L ℚ _ * _ from ?_, (t.ex_right_commutes_with h).symm⟩
  rw [ad_embed_eq_mapMatrix (rational_centralizer_maps_to_R c), ← mul_assoc, mem_congruent_subgroup_iff_approx.1 (t.ex_in_integral_set h) _ (rational_centralizer_maps_to_R c), mul_assoc, mul_assoc, ← t.ex_adj_commutation, ← t.ex_mul_of_mem h (ad_map_in_centralizer _),
    ← t.ex_mul_of_mem (ad_map_in_centralizer _) h, w]
end transfer_data_e7_padic_matrix_and_dense_action
omit [CharZero K]
theorem hom_of_invertible_with_X_condition {α α' : sq_matrix D.n ℚ} (a : parabolic_automorphism_structure D.L α) (i : α * α' = 1) {x} (h : x ∈ D.X) (h' : integrality_conditions_main α x ∈ D.X) : D.Hom D α :=
  ⟨a, fun y u => (connectedComponentIn_eq h').ge (linear_map_preserves_solution_set (α := map_to_real_x α) (fun _ => (matrix_set_preserved_under_ring_hom (Rat.castHom ℝ) a).special_mu_set
    ((rat_det_mul α α').symm.trans ((congrArg map_to_real_x i).trans coe_matrix_one))) ((connectedComponentIn_eq h).le u))⟩
end almost_complex_lattice_automorphic.E7
