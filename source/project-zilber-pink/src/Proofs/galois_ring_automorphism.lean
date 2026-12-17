import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
variable {n m r : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

abbrev fixed_weight_structure := ℂ ≃+* ℂ
def matrix_conjugate : fixed_weight_structure := starRingAut
theorem star_aut_is_star (a : ℂ) : matrix_conjugate a = star a := rfl
variable (L) in
def B : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ := LinearMap.mk₂ ℂ (fun x y => ad L ℂ x *ᵥ y) (fun x y z => by rw [ad_additive_adjoint_structure_constants, add_mulVec])
  (fun c x y => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
def S (σ : fixed_weight_structure) : vec_2 n ℂ →ₛₗ[σ.toRingHom] vec_2 n ℂ :=
  ⟨⟨fun x => σ ∘ x, fun _ _ => funext fun _ => map_add σ _ _⟩, fun _ _ => funext fun _ => map_mul σ _ _⟩
def monotone_predicate_le (E : IntermediateField ℚ ℂ) (x : vec_2 n ℂ) : Prop := ∀ k, x k ∈ E
def transcendental_witness (E : IntermediateField ℚ ℂ) (σ ρ : fixed_weight_structure) : Prop := ∀ a ∈ E, star a = a → σ a = ρ a
section
variable (σ ρ : fixed_weight_structure) (x y z : vec_2 n ℂ)
theorem b_eq_ad_mul_vec : B L x y = ad L ℂ x *ᵥ y := rfl
theorem b_antisymmetric : B L x y = -B L y x := ad_antisymmetric_simultaneous_diagonalization_lie x y
theorem b_self_zero : B L x x = 0 := ad_self_zero x
theorem b_jacobi_identity : B L x (B L y z) = B L (B L x y) z + B L y (B L x z) := twisted_discriminant x y z
theorem s_smul_compat (c : ℂ) : S σ (c • x) = σ c • S σ x := funext fun _ => map_mul σ _ _
theorem s_preserves_b : S σ (B L x y) = B L (S σ x) (S σ y) := funext fun i =>
  show σ ((ad L ℂ x *ᵥ y) i) = (ad L ℂ (σ ∘ x) *ᵥ σ ∘ y) i by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem s_matrix_compat (M : Matrix (Fin m) (Fin n) ℂ) : S σ (M *ᵥ x) = M.map σ *ᵥ S σ x := funext fun i =>
  show σ ((M *ᵥ x) i) = (M.map σ *ᵥ σ ∘ x) i by simp [mulVec, dotProduct]
theorem s_composition : S σ (S ρ x) = S (ρ.trans σ) x := rfl
theorem s_symm_inverse_right : S σ.symm (S σ x) = x := funext fun _ => σ.symm_apply_apply _
theorem s_symm_inverse_left : S σ (S σ.symm x) = x := funext fun _ => σ.apply_symm_apply _
theorem s_conj_involution : S matrix_conjugate (S matrix_conjugate x) = x := funext fun _ => star_star _
theorem s_fixes_real (y : vec_2 n ℝ) : S matrix_conjugate (unit_conjugate y) = unit_conjugate y := funext fun _ => conj_ofReal _
theorem real_embed_preserves_ad (u v : vec_2 n ℝ) : unit_conjugate (ad L ℝ u *ᵥ v) = B L (unit_conjugate u) (unit_conjugate v) := by rw [b_eq_ad_mul_vec, ad_complex_lifts_real, mat_vec_mul_commutes_real_embedding]
theorem real_embed_injective : Function.Injective (unit_conjugate (n := n)) := fun _ _ e => funext fun i => ofReal_injective (congrFun e i)
variable {σ ρ x y z}
theorem s_nonzero_preservation (h : x ≠ 0) : S σ x ≠ 0 := fun e => h (by rw [← s_symm_inverse_right σ x, e, map_zero])
theorem exp_action_on_X (h : S matrix_conjugate x = x) : ∃ y, unit_conjugate y = x := ⟨fun i => (x i).re, funext fun i => conj_eq_iff_re.1 (congrFun h i)⟩
theorem monotone_predicate_le.congr (h : monotone_predicate_le E x) (a : ∀ a ∈ E, ρ a = σ a) : S ρ x = S σ x := funext fun k => a _ (h k)
theorem monotone_predicate_le.conj (h : monotone_predicate_le E x) (a : ∀ a ∈ E, ρ a = star (σ a)) : S ρ x = S matrix_conjugate (S σ x) := funext fun k => a _ (h k)
theorem monotone_predicate_le.swap_flag (h : monotone_predicate_le E x) (cm : matrix_entrywise_bounded_analytic E) (σ : fixed_weight_structure) : S matrix_conjugate (S σ x) = S σ (S matrix_conjugate x) := funext fun k => (cm.2.2 σ _ (h k)).2.symm
theorem monotone_predicate_le.add (h : monotone_predicate_le E x) (h' : monotone_predicate_le E y) : monotone_predicate_le E (x + y) := fun k => add_mem (h k) (h' k)
theorem monotone_predicate_le.smul {c : ℂ} (a : c ∈ E) (h : monotone_predicate_le E x) : monotone_predicate_le E (c • x) := fun k => mul_mem a (h k)
theorem monotone_predicate_le.commutator_x (h : monotone_predicate_le E x) (h' : monotone_predicate_le E y) : monotone_predicate_le E (B L x y) := fun i =>
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun k _ => mul_mem (by
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun l _ => mul_mem (h l) (intCast_mem E _)) (h' k)
theorem eigenvalue_negation_under_conj {J : vec_2 n ℝ} {μ : ℤ} (h : B L (unit_conjugate J) x = (I * μ) • x) : B L (unit_conjugate J) (S matrix_conjugate x) = (I * (-μ : ℤ)) • S matrix_conjugate x := by
  rw [← s_fixes_real J, ← s_preserves_b, h, s_smul_compat, star_aut_is_star]; simp
theorem integer_scalar_injective {μ ν : ℤ} (h : (I * μ) • x = (I * ν) • x) (d : x ≠ 0) : μ = ν :=
  Int.cast_injective (mul_left_cancel₀ I_ne_zero (smul_left_injective ℂ d h))
theorem star_mem_x (cm : matrix_entrywise_bounded_analytic E) {a : ℂ} (h : a ∈ E) : star a ∈ E := (cm.2.2 matrix_conjugate a h).1
theorem transcendental_witness.symm (h : transcendental_witness E σ ρ) : transcendental_witness E ρ σ := fun u v w => (h u v w).symm
theorem transcendental_witness.iterate_R_ge_two (cm : matrix_entrywise_bounded_analytic E) (h : transcendental_witness E σ ρ) : (∀ a ∈ E, ρ a = σ a) ∨ ∀ a ∈ E, ρ a = star (σ a) := by
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := cm.2.1
  obtain ⟨d, d1, d2, d3⟩ : ∃ d ∈ E, d ≠ 0 ∧ star d = -d := ⟨b - star b, sub_mem bound_iterated (star_mem_x cm bound_iterated),
    fun e => k_leq_R_bound (conj_eq_iff_im.1 (sub_eq_zero.1 e).symm), by simp⟩
  have k := h (d * d) (mul_mem d1 d1) (by simp [d3])
  have u : ∀ a ∈ E, σ a + star (σ a) = ρ a + ρ (star a) ∧ σ d * (σ a - star (σ a)) = ρ d * (ρ a - ρ (star a)) := fun a m => by
    rw [← (cm.2.2 σ a m).2, ← map_add, ← map_add, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
    exact ⟨h _ (add_mem m (star_mem_x cm m)) (by simp [add_comm]), h _ (mul_mem d1 (sub_mem m (star_mem_x cm m))) (by
      rw [star_mul', d3, star_sub, star_star]; ring)⟩
  have z : (2 : ℂ) * ρ d ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero ρ).2 d2)
  rw [map_mul, map_mul] at k
  refine (mul_self_eq_mul_self_iff.1 k).imp (fun e a m => mul_left_cancel₀ z ?_) fun e a m => mul_left_cancel₀ z ?_
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
end

theorem index_to_variable (cm : matrix_entrywise_bounded_analytic E) : ∃ θ ∈ E, IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : fixed_weight_structure, σ θ = ρ θ → transcendental_witness E σ ρ) ∧
    ∃ T : Finset fixed_weight_structure, (∀ ρ : fixed_weight_structure, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  have := cm.1
  let K : IntermediateField ℚ ℂ := E ⊓ (matrix_conjugate.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField
    fun q => map_ratCast matrix_conjugate q
  have : FiniteDimensional ℚ K := .of_injective (IntermediateField.inclusion (inf_le_left : K ≤ E)).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left)
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  have al : IsAlgebraic ℤ (t : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))
  obtain ⟨N, triangular_action_conditions, hN⟩ := al.exists_integral_multiple
  have t2 : star (t : ℂ) = t := t.2.2
  refine ⟨N • t, zsmul_mem t.2.1 N, hN, by rw [star_zsmul, t2], fun σ ρ e a a1 a2 => ?_, ?_⟩
  · rw [map_zsmul, map_zsmul] at e
    have : K ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q =>
        (map_ratCast σ q).trans (map_ratCast ρ q).symm := by
      rw [← IntermediateField.lift_top ℚ K, ← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
      exact smul_right_injective ℂ triangular_action_conditions e
    exact this ⟨a1, a2⟩
  · obtain ⟨p, p1, p2⟩ := hN
    generalize N • (t : ℂ) = θ at *
    have f : (Set.range fun σ : fixed_weight_structure => σ θ).Finite := (p.rootSet_finite ℂ).subset (by
      rintro _ ⟨σ, rfl⟩
      exact (Polynomial.mem_rootSet_of_ne p1.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom θ p).trans
        ((congrArg _ p2).trans (map_zero _))))
    obtain ⟨s, hs⟩ := (Set.surjOn_image (fun σ : fixed_weight_structure => σ θ) Set.univ).exists_bijOn_subset
    have g := (f.subset (Set.image_subset_range _ s)).of_finite_image hs.2.injOn
    exact ⟨g.toFinset, fun ρ => (hs.2.surjOn ⟨ρ, trivial, rfl⟩).imp fun σ a => ⟨g.mem_toFinset.2 a.1, a.2⟩,
      fun σ a ρ b => hs.2.injOn (g.mem_toFinset.1 a) (g.mem_toFinset.1 b)⟩

section
variable {V W : Submodule ℂ (vec_2 n ℂ)} {e f : Fin r → vec_2 n ℂ} {c : Fin r → ℂ} {x y : vec_2 n ℂ} {σ ρ : fixed_weight_structure}
variable (L V W) in
def transpose_2 : Submodule ℂ (vec_2 n ℂ) := ⨅ v ∈ V, W.comap ((B L).flip v)
theorem orthogonal_complement_mem_iff : x ∈ transpose_2 L V W ↔ ∀ v ∈ V, B L x v ∈ W := by simp [transpose_2, Submodule.mem_iInf]
theorem orthogonal_complement_is_lie_sub (h : W ≤ V) : Lie.Sub L (transpose_2 L V W) := fun x a y b => orthogonal_complement_mem_iff.2 fun v m => by
  rw [show B L (commutator_x L ℂ x y) v = _ from eq_sub_of_add_eq (b_jacobi_identity x y v).symm]
  exact sub_mem (orthogonal_complement_mem_iff.1 a _ (h (orthogonal_complement_mem_iff.1 b v m))) (orthogonal_complement_mem_iff.1 b _ (h (orthogonal_complement_mem_iff.1 a v m)))
theorem shift_deriv (s : Lie.Sub L V) (h : ∀ v ∈ V, ∀ w ∈ W, B L v w ∈ W) (x : vec_2 n ℂ) : Lie.Sub L (V ⊓ W.comap (B L x)) :=
  fun u a v b => ⟨s u a.1 v b.1, show B L x (B L u v) ∈ W by
    rw [b_jacobi_identity, b_antisymmetric]; exact add_mem (neg_mem (h v b.1 _ a.2)) (h u a.1 _ b.2)⟩
theorem comap_lie_sub_of_symmetry (s : Lie.Sub L V) (σ : fixed_weight_structure) : Lie.Sub L (V.comap (S σ)) := fun u a v b =>
  show S σ (B L u v) ∈ V by rw [s_preserves_b]; exact s _ a _ b
theorem comap_lie_sub_of_bilinear_map {g : vec_2 m ℂ →ₗ[ℂ] vec_2 n ℂ} (h : ∀ u v, g (B L' u v) = B L (g u) (g v)) (s : Lie.Sub L V) :
    Lie.Sub L' (V.comap g) := fun u a v b => show g (B L' u v) ∈ V by rw [h]; exact s _ a _ b
variable (L e f) in
def vanishing_propagation : Submodule ℂ (vec_2 n ℂ) := sInf {W | Lie.Sub L W ∧ ∀ i, e i ∈ W ∧ f i ∈ W}
theorem mem_pow_of_subset : Lie.Sub L (vanishing_propagation L e f) := fun x a y b => Submodule.mem_sInf.2 fun W h =>
  h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h)
theorem minimal_lie_sub_closed_under_B (a : x ∈ vanishing_propagation L e f) (b : y ∈ vanishing_propagation L e f) : B L x y ∈ vanishing_propagation L e f := mem_pow_of_subset x a y b
theorem e_i_in_minimal_lie_sub (i : Fin r) : e i ∈ vanishing_propagation L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).1
theorem f_i_in_minimal_lie_sub (i : Fin r) : f i ∈ vanishing_propagation L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).2
theorem minimal_lie_sub_is_least (s : Lie.Sub L W) (h : ∀ i, e i ∈ W ∧ f i ∈ W) : vanishing_propagation L e f ≤ W := sInf_le ⟨s, h⟩
theorem exists_nonneg_weight_vector (h : ∀ v ∈ vanishing_propagation L e f, ∀ w ∈ W, B L v w ∈ W) (a : ∀ i, B L x (e i) ∈ W ∧ B L x (f i) ∈ W) : x ∈ transpose_2 L (vanishing_propagation L e f) W :=
  orthogonal_complement_mem_iff.2 fun _ m => (minimal_lie_sub_is_least (shift_deriv mem_pow_of_subset h x) (fun i => ⟨⟨e_i_in_minimal_lie_sub i, (a i).1⟩, f_i_in_minimal_lie_sub i, (a i).2⟩) m).2
theorem symmetry_maps_minimal_into_sub (s : Lie.Sub L W) (h : ∀ i, S σ (e i) ∈ W ∧ S σ (f i) ∈ W) (a : x ∈ vanishing_propagation L e f) : S σ x ∈ W := minimal_lie_sub_is_least (comap_lie_sub_of_symmetry s σ) h a
theorem B_with_bot_is_bot : ∀ v ∈ V, ∀ w ∈ (⊥ : Submodule ℂ (vec_2 n ℂ)), B L v w ∈ (⊥ : Submodule ℂ (vec_2 n ℂ)) := fun v _ w z => by
  rw [show w = 0 from z, map_zero]; exact zero_mem _

variable (L E A e f c) in
structure principal_element_conditions : Prop where
  two : ∀ i, A i i = 2
  e0 : ∀ i, e i ≠ 0
  spectral_sum_mul_e : ∀ i, monotone_predicate_le E (e i)
  auxiliary_complex_matrix_G_result : ∀ i, monotone_predicate_le E (f i)
  property_embedding_monotone_in_R : ∀ i, S matrix_conjugate (e i) = c i • f i
  he : ∀ i j, B L (B L (e j) (f j)) (e i) = (A i j : ℂ) • e i
  eval_shifted : ∀ i j, i ≠ j → B L (e i) (f j) = 0
variable (L E e f) in
def good_eta_pair : Prop := ∀ σ : fixed_weight_structure, transcendental_witness E σ (.refl ℂ) ∨ ∀ i j, B L (S σ (e i)) (e j) = 0 ∧ B L (S σ (e i)) (f j) = 0
namespace principal_element_conditions
variable (t : principal_element_conditions L E A e f c) (i j : Fin r)
include t
theorem c_i_nonzero : c i ≠ 0 := left_ne_zero_of_smul (t.property_embedding_monotone_in_R i ▸ s_nonzero_preservation (t.e0 i))
theorem f_i_nonzero : f i ≠ 0 := right_ne_zero_of_smul (t.property_embedding_monotone_in_R i ▸ s_nonzero_preservation (t.e0 i))
theorem ad_B_E_L_identity : B L (B L (e i) (f i)) (e i) = (2 : ℂ) • e i := by rw [t.he, t.two]; simp
theorem h_nonzero : B L (e i) (f i) ≠ 0 := fun z => smul_ne_zero two_ne_zero (t.e0 i) ((t.ad_B_E_L_identity i).symm.trans (by rw [z]; simp))
theorem construct_H_from_e : star (c i) = c i := by
  have a : star (c i) • S matrix_conjugate (f i) = e i := by rw [← star_aut_is_star, ← s_smul_compat, ← t.property_embedding_monotone_in_R, s_conj_involution]
  have b : star (c i) • S matrix_conjugate (B L (e i) (f i)) = -c i • B L (e i) (f i) := by
    rw [s_preserves_b, ← map_smul, a, t.property_embedding_monotone_in_R, map_smul, LinearMap.smul_apply, b_antisymmetric, smul_neg, neg_smul]
  have d := congrArg (fun v => star (c i) • B L (e i) (S matrix_conjugate v)) (t.ad_B_E_L_identity i)
  have k := b_jacobi_identity (L := L) (B L (e i) (f i)) (e i) (f i)
  rw [b_self_zero, t.ad_B_E_L_identity, map_smul, LinearMap.smul_apply] at k
  beta_reduce at d
  rw [s_preserves_b, ← map_smul, ← LinearMap.smul_apply, ← map_smul, b, s_smul_compat, t.property_embedding_monotone_in_R, map_ofNat] at d
  simp only [map_smul, LinearMap.smul_apply] at d
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (t.c_i_nonzero i)) (smul_left_injective ℂ (t.h_nonzero i) (by
    beta_reduce; linear_combination (norm := module) (c i * c i) • k - d))
theorem sf : S matrix_conjugate (f i) = (c i)⁻¹ • e i := by
  rw [eq_inv_smul_iff₀ (t.c_i_nonzero i), ← t.construct_H_from_e, ← star_aut_is_star, ← s_smul_compat, ← t.property_embedding_monotone_in_R, s_conj_involution]
theorem coprimality_of_Z_up : S matrix_conjugate (B L (e i) (f i)) = -B L (e i) (f i) := by
  rw [s_preserves_b, t.property_embedding_monotone_in_R, t.sf, map_smul, map_smul, LinearMap.smul_apply, inv_smul_smul₀ (t.c_i_nonzero i), b_antisymmetric]
theorem unit_factor_of_two : B L (B L (e j) (f j)) (f i) = -(A i j : ℂ) • f i := by
  have d := congrArg (S matrix_conjugate) (t.he i j)
  rw [s_preserves_b, t.coprimality_of_Z_up, s_smul_compat, t.property_embedding_monotone_in_R, map_intCast, map_smul, map_neg, LinearMap.neg_apply, smul_comm] at d
  rw [neg_smul, ← smul_right_injective _ (t.c_i_nonzero i) d, neg_neg]
theorem h_lift_zmod : B L (B L (e i) (f i)) (B L (e j) (f j)) = 0 := by rw [b_jacobi_identity, t.he, t.unit_factor_of_two]; simp
theorem c_i_in_E (cm : matrix_entrywise_bounded_analytic E) : c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (t.f_i_nonzero i)
  rw [(eq_div_iff a).2 (congrFun (t.property_embedding_monotone_in_R i) k).symm]
  exact div_mem (star_mem_x cm (t.spectral_sum_mul_e i k)) (t.auxiliary_complex_matrix_G_result i k)
theorem bounded_moment_condition (σ : fixed_weight_structure) : S σ (f i) = (σ (c i))⁻¹ • S (matrix_conjugate.trans σ) (e i) := by
  rw [← s_composition, t.property_embedding_monotone_in_R, s_smul_compat, inv_smul_smul₀ ((map_ne_zero σ).2 (t.c_i_nonzero i))]
theorem S_preserves_span_e_f (a : x ∈ vanishing_propagation L e f) : S matrix_conjugate x ∈ vanishing_propagation L e f := symmetry_maps_minimal_into_sub mem_pow_of_subset (fun i =>
  ⟨by rw [t.property_embedding_monotone_in_R]; exact Submodule.smul_mem _ _ (f_i_in_minimal_lie_sub i), by rw [t.sf]; exact Submodule.smul_mem _ _ (e_i_in_minimal_lie_sub i)⟩) a
theorem S_sigma_preserves_span_e_f (cm : matrix_entrywise_bounded_analytic E) (p : transcendental_witness E σ (.refl ℂ)) (a : x ∈ vanishing_propagation L e f) : S σ x ∈ vanishing_propagation L e f := by
  have : ∀ v ∈ vanishing_propagation L e f, monotone_predicate_le E v → S σ v ∈ vanishing_propagation L e f := fun v a b => (transcendental_witness.iterate_R_ge_two cm p.symm).elim
    (fun k => by rw [b.congr k]; exact a) fun k => by rw [b.conj k]; exact t.S_preserves_span_e_f a
  exact symmetry_maps_minimal_into_sub mem_pow_of_subset (fun i => ⟨this _ (e_i_in_minimal_lie_sub i) (t.spectral_sum_mul_e i), this _ (f_i_in_minimal_lie_sub i) (t.auxiliary_complex_matrix_G_result i)⟩) a
theorem mapped_G_satisfies_condition (F : good_eta_pair L E e f) (p : ¬ transcendental_witness E σ ρ) (a : x ∈ vanishing_propagation L e f) (b : y ∈ vanishing_propagation L e f) : B L (S σ x) (S ρ y) = 0 := by
  have k : ∀ τ : fixed_weight_structure, transcendental_witness E τ (σ.trans ρ.symm) → ∀ i, S τ (e i) ∈ transpose_2 L (vanishing_propagation L e f) ⊥ := fun τ q i =>
    exists_nonneg_weight_vector B_with_bot_is_bot ((F τ).resolve_left (fun s => p fun u v w =>
      ρ.symm_apply_eq.1 ((q u v w).symm.trans (s u v w))) i)
  have := orthogonal_complement_mem_iff.1 (symmetry_maps_minimal_into_sub (σ := σ.trans ρ.symm) (orthogonal_complement_is_lie_sub bot_le) (fun i => ⟨k _ (fun _ _ _ => rfl) i, by
    rw [t.bounded_moment_condition]; exact Submodule.smul_mem _ _ (k _ (fun u _ w => (congrArg (σ.trans ρ.symm) w :)) i)⟩) a) y b
  rw [← s_symm_inverse_left ρ (S σ x), ← s_preserves_b, s_composition, show B L _ y = 0 from this, map_zero]
theorem mk' (cm : matrix_entrywise_bounded_analytic E) (eval_shift_hom : finite_type_cartan_matrix A ∧ 0 < r) (F : good_eta_pair L E e f) {J : vec_2 n ℝ} {μ : fixed_weight_structure → Fin r → ℤ}
    (h : ∀ σ i, B L (unit_conjugate J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ vanishing_propagation L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : root_data_structure L J E A ⊤, P.normalization_structure ∧ P.μ = μ := by
  have top_level_sigma_equals_base : ∀ x, x ∈ cons_bit (⊤ : nat_le_mul_class n) := fun x => lie_algebra_galois_descent.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, eval_shift_hom, fun i => ⟨t.e0 i, fun k => ⟨t.spectral_sum_mul_e i k, t.auxiliary_complex_matrix_G_result i k⟩, t.property_embedding_monotone_in_R i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.eval_shifted i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => top_level_sigma_equals_base _, fun _ _ => top_level_sigma_equals_base _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => symmetry_maps_minimal_into_sub w.1 (fun i => ⟨w.2 σ i, by
      rw [t.bounded_moment_condition]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w_of_EE_identity w_of_WEx_identity σ i j => (F σ).elim
    (fun p => minimal_lie_sub_is_least w_of_EE_identity w_of_WEx_identity (minimal_lie_sub_closed_under_B (t.S_sigma_preserves_span_e_f cm p (e_i_in_minimal_lie_sub i)) (e_i_in_minimal_lie_sub j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : transcendental_witness E σ (.refl ℂ)
  · rcases transcendental_witness.iterate_R_ge_two cm p.symm with k | k
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).congr k]; exact t.h_lift_zmod i j
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).conj k, show S matrix_conjugate (S (.refl ℂ) (B L (e i) (f i))) = _ from t.coprimality_of_Z_up i, map_neg, LinearMap.neg_apply, t.h_lift_zmod, neg_zero]
  · exact t.mapped_G_satisfies_condition F p (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)) (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub j) (f_i_in_minimal_lie_sub j))
end principal_element_conditions
end

variable {J : vec_2 n ℝ} {U : nat_le_mul_class n} (P : root_data_structure L J E A U) {σ ρ : fixed_weight_structure}
theorem three_way_shifted_sum : principal_element_conditions L E A P.e P.f P.c := ⟨P.eval_shift_hom.1.two, fun i => (P.mem i).1, fun i k => ((P.mem i).2.1 k).1,
  fun i k => ((P.mem i).2.1 k).2, fun i => (P.mem i).2.2, fun i j => (P.rel i j).1.trans (Int.cast_smul_eq_zsmul ℂ _ _).symm,
  fun i j => (P.rel i j).2⟩
theorem eigenvalue_equation_for_P_e (σ : fixed_weight_structure) (i : Fin r) : B L (unit_conjugate J) (S σ (P.e i)) = (I * P.μ σ i) • S σ (P.e i) := P.eigenvalue_equation_for_P_e σ i
theorem mu_independent_on_E (h : ∀ a ∈ E, ρ a = σ a) : P.μ ρ = P.μ σ := funext fun i => integer_scalar_injective
  (by rw [← eigenvalue_equation_for_P_e, ((three_way_shifted_sum P).spectral_sum_mul_e i).congr h, eigenvalue_equation_for_P_e]) (s_nonzero_preservation (σ := ρ) ((three_way_shifted_sum P).e0 i))
theorem mu_negates_under_star (h : ∀ a ∈ E, ρ a = star (σ a)) : P.μ ρ = -P.μ σ := funext fun i => integer_scalar_injective
  (by rw [← eigenvalue_equation_for_P_e, ((three_way_shifted_sum P).spectral_sum_mul_e i).conj h, eigenvalue_negation_under_conj (eigenvalue_equation_for_P_e P σ i)]; rfl) (s_nonzero_preservation (σ := ρ) ((three_way_shifted_sum P).e0 i))
theorem bilinear_form_action_on_basis (cm : matrix_entrywise_bounded_analytic E) (σ : fixed_weight_structure) (i : Fin r) : B L (unit_conjugate J) (S σ (P.f i)) = -(I * P.μ σ i) • S σ (P.f i) := by
  rw [(three_way_shifted_sum P).bounded_moment_condition, map_smul, eigenvalue_equation_for_P_e, mu_negates_under_star P (σ := σ) fun a m => (cm.2.2 σ a m).2, smul_comm]; simp
theorem gen {W : Submodule ℂ (vec_2 n ℂ)} (s : Lie.Sub L W) (h : ∀ σ i, S σ (P.e i) ∈ W) : cons_bit U ≤ W := P.gen.2 ⟨s, h⟩
theorem span_le_subalgebra : vanishing_propagation L P.e P.f ≤ cons_bit U := minimal_lie_sub_is_least P.gen.1.1 fun i => ⟨P.gen.1.2 (.refl ℂ) i,
  show S (.refl ℂ) _ ∈ _ from (three_way_shifted_sum P).bounded_moment_condition i _ ▸ Submodule.smul_mem _ _ (P.gen.1.2 _ i)⟩
theorem witt_ideal {x y : vec_2 n ℂ} (a : x ∈ cons_bit U) (b : y ∈ vanishing_propagation L P.e P.f) : B L x y ∈ vanishing_propagation L P.e P.f := by
  have k : ∀ σ i j, B L (S σ (P.e i)) (P.e j) ∈ vanishing_propagation L P.e P.f := P.witt_ideal _ mem_pow_of_subset fun i => ⟨e_i_in_minimal_lie_sub i, f_i_in_minimal_lie_sub i⟩
  refine orthogonal_complement_mem_iff.1 (gen P (orthogonal_complement_is_lie_sub le_rfl) (fun σ i => exists_nonneg_weight_vector mem_pow_of_subset fun j => ⟨k σ i j, ?_⟩) a) y b
  have := (three_way_shifted_sum P).S_preserves_span_e_f (k (σ.trans matrix_conjugate) i j)
  rwa [s_preserves_b, ← s_composition matrix_conjugate σ, s_conj_involution, (three_way_shifted_sum P).property_embedding_monotone_in_R, map_smul, Submodule.smul_mem_iff _ ((three_way_shifted_sum P).c_i_nonzero j)] at this

end almost_complex_lattice_automorphic.LT.A
