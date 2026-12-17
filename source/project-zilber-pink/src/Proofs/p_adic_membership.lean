import Proofs.matrix_integrality_subring
import Proofs.property_transfer_ring_hom

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_pull_family
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open algebraic_group_decomposition.differential_order (diagonal_torus_element_root_group_frobenius prod_pow_units)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over renaming_disjoint_prop map_int_to_rat)
variable {p : ℕ} (v : matrix_degree_bounded.transcendental_witness p)
theorem inverse_relation_from_unit {z : ℤ} (c : IsCoprime z p) : ∃ w ∈ v.V, w * z = 1 := by
  obtain ⟨r, s, t⟩ := c.map (Int.castRingHom v.V)
  obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
    v.lt.ne (by simpa using (v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
  exact ⟨w, w.2, by simpa using congrArg v.V.subtype q⟩
theorem nonunit_iff_valuation_lt_one {w : ℂ} (h : w ∈ v.V) : w * p ≠ 1 := fun q => by
  have := congrArg v.V.valuation q
  rw [map_mul, map_one] at this
  exact ((mul_le_of_le_one_left' ((v.V.valuation_le_one_iff w).2 h)).trans_lt v.lt).ne this
theorem valuation_descent {x : ℚ} (h : (x : ℂ) ∈ v.V) : ¬ p ∣ x.den := fun ⟨r, e⟩ => by
  obtain ⟨w, m, q⟩ := inverse_relation_from_unit v (z := x.num) (Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.coprime_dvd_right ⟨r, e⟩ x.reduced))
  have : (x.num : ℂ) = x * (p * r) := by
    have := x.mul_den_eq_num
    rw [e] at this
    exact_mod_cast this.symm
  exact nonunit_iff_valuation_lt_one v (mul_mem (mul_mem m h) (natCast_mem _ r)) (by rw [← q, this]; ring)
theorem wronskian_growth_bound {F : Type} [Field F] (f : F →+* ℂ) (d : ℕ) (c : d.Coprime p) : IsUnit (d : (v.V.comap f).toSubring) := by
  obtain ⟨w, m, q⟩ := inverse_relation_from_unit v (Nat.isCoprime_iff_coprime.2 c)
  rw [Int.cast_natCast, ← map_natCast f] at q
  exact IsUnit.of_mul_eq_one ⟨(d : F)⁻¹, show f _ ∈ v.V by rwa [map_inv₀, inv_eq_of_mul_eq_one_left q]⟩
    (Subtype.ext (by simpa using mul_inv_cancel₀ (a := (d : F)) fun z => by simp [z] at q))
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {α α' β : sq_matrix D.n ℚ} {d j N : ℕ}
theorem scaled_alpha_in_v (h : multiplier_structure D D d α) : monotone_predicate_le v.V ((d : ℂ) • le_pow_base_bound α) := fun a b => by
  obtain ⟨Z, z⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
  have z' : (Z a b : ℂ) = d * α a b := by exact_mod_cast (congrFun₂ z a b : (Z a b : ℚ) = d * α a b)
  exact (z' ▸ intCast_mem v.V (Z a b) : (d : ℂ) * α a b ∈ v.V)
theorem p_adic_condition_implies_v_membership : matroid_structure_entropy_decomposition_determinant_4 D p α → monotone_predicate_le v.V (le_pow_base_bound α) := fun ⟨d, c, h⟩ => by
  obtain ⟨w, m, q⟩ := inverse_relation_from_unit v (Nat.isCoprime_iff_coprime.2 c)
  have := (scaled_alpha_in_v v h).smul m
  rwa [smul_smul, ← Int.cast_natCast, q, one_smul] at this
theorem inverse_preserves_p_adic_condition : matroid_structure_entropy_decomposition_determinant_4 D p α → matroid_structure_entropy_decomposition_determinant_4 D p α⁻¹ := fun ⟨d, c, h⟩ => ⟨d, c, inv_integral_extension_automorphism h⟩
theorem product_preserves_p_adic_condition : matroid_structure_entropy_decomposition_determinant_4 D p α → matroid_structure_entropy_decomposition_determinant_4 D p β → matroid_structure_entropy_decomposition_determinant_4 D p (α * β) := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.mul_left c', mul_integral_extension_automorphism_3 h h'⟩
theorem element_of_set_satisfies_p_adic_condition {γ} (h : γ ∈ D.tag_of N) : matroid_structure_entropy_decomposition_determinant_4 D p (int_vec_to_rat γ) := ⟨1, Nat.coprime_one_left p, unit_for h⟩
variable [Fact p.Prime]
theorem zeta_eval_pair (j : ℕ) : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)
theorem p_power_coprime_condition (h : multiplier_structure D D d α) (k : semiconj_map p α ∈ unit_approximation_set D p 3) (u : monotone_predicate_le v.V (((p ^ j : ℕ) : ℂ) • le_pow_base_bound α)) (u' : monotone_predicate_le v.V (((p ^ j : ℕ) : ℂ) • le_pow_base_bound α⁻¹)) :
    multiplier_structure D D (p ^ j) α := by
  have t : ∀ α : sq_matrix D.n ℚ, (∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α)) → monotone_predicate_le v.V (((p ^ j : ℕ) : ℂ) • le_pow_base_bound α) → ∃ A, map_int_to_rat A = ((p ^ j : ℕ) : ℚ) • α := fun α i u =>
    den_one_iff_int_mul.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · exact valuation_descent v (by simpa using u a b) (z ▸ ld)
      · refine norm_le_one_denominator_coprime (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
        rw [Rat.cast_mul, Rat.cast_natCast, norm_mul]
        exact mul_le_one₀ (nat_le_pow_T _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, a, b, c, -⟩ := iff_integral_extension_automorphism.1 h
  exact iff_integral_extension_automorphism.2 ⟨pow_pos hasDerivAt_product_scaled.pos _, a, b, c, t _ (fun _ => modular_set_implies_condition k) u, t _ (fun q => det_inv_eq_inv_det (p := p) h ▸ integral_iff_unit_everywhere.1 k.2.2 q) u'⟩

variable (e : p_adic_data_structure D 𝒞 p)
abbrev semiconj_submodule : e.W →+* ℂ := e.w.V.subtype.comp e.ι
def ackermann_13 : Subfield ℂ := e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)
variable {e} {g g' : sq_matrix e.s.N ℂ} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {S : Matrix (Fin D.n) (Fin e.s.N) e.W}
theorem inverse_transform_preserves_offset (h : multiplier_structure D D d α) (o : renaming_disjoint_prop e.w D α) : renaming_disjoint_prop e.w D α⁻¹ := fun x c => by
  have := o _ (annihilator_preserved_under_exponential (inv_integral_extension_automorphism h) c)
  rwa [mulVec_mulVec, unit_mul_inv_eq_one_sieve_and_relation_foundation h, one_mulVec, Iff.comm] at this
theorem matrix_map_in_v {a b : Type} (x : Matrix a b e.W) : monotone_predicate_le e.w.V (matrix_to_complex e x) := fun _ _ => (e.ι _).2
theorem matrix_map_injective {a b : Type} {x y : Matrix a b e.W} (h : matrix_to_complex e x = matrix_to_complex e y) : x = y :=
  Matrix.ext fun i j => inclusion_map_injective_pade_approximation_main _ (Subtype.ext (congrFun₂ h i j))
theorem det_one_automorphic_torus_weight : matrix_to_complex e (1 : arithmetic_galois_representation_data e) = 1 := map_one (semiconj_submodule e).mapMatrix
theorem map_pow_matrix_integrality_p_adic (x : arithmetic_galois_representation_data e) (j : ℕ) : matrix_to_complex e (x ^ j) = matrix_to_complex e x ^ j := map_pow (semiconj_submodule e).mapMatrix x j
theorem map_diagonal (x : Fin e.s.N → e.W) : matrix_to_complex e (diagonal x) = diagonal fun i => semiconj_submodule e (x i) := diagonal_map (map_zero (semiconj_submodule e))
theorem map_scalar_pow_smul {a b : Type} (x : Matrix a b e.W) (j : ℕ) : matrix_to_complex e ((p : e.W) ^ j • x) = (p : ℂ) ^ j • matrix_to_complex e x := Matrix.ext fun _ _ =>
  (map_mul (semiconj_submodule e) _ _).trans (by rw [map_pow, map_natCast]; rfl)
theorem unit_scaling_preserves_V {b : Type} {E : Matrix _ b ℂ} {k : arithmetic_galois_representation_data e} (u : IsUnit k) : respects_quadratic_scaling e.w.V E (matrix_to_complex e k * E) := unit_map_preserves_matrix_equiv (f := semiconj_submodule e) (fun _ => (e.ι _).2) u
theorem toW (h : ∀ i j, g i j ∈ ackermann_13 e) (u : monotone_predicate_le e.w.V g) : ∃ G : arithmetic_galois_representation_data e, matrix_to_complex e G = g ∧ G.map e.sigma_on_W = G :=
  ⟨of fun i j => ⟨⟨g i j, (h i j).1⟩, u i j⟩, rfl, Matrix.ext fun i j => Subtype.ext (Subtype.ext ((e.hK.1 _).trans (h i j).2))⟩
theorem down_lemma {Γ Γ' : arithmetic_galois_representation_data e} (h : L.parabolic_automorphism_structure e.H.L g) (i : g * g' = 1) (s : g ∈ algebraic_group_decomposition.approx_condition_A e.H ℂ (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ)) (a : matrix_to_complex e Γ = (p : ℂ) ^ N • g)
    (b : matrix_to_complex e Γ' = (p : ℂ) ^ N • g') : p_adic_field_data p e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) N Γ := by
  refine ⟨fun x => matrix_map_injective ?_, ⟨Γ', matrix_map_injective ?_⟩, fun i j z => by_contra fun c => z (inclusion_map_injective_pade_approximation_main _ (Subtype.ext ?_))⟩
  · have k : ∀ x, matrix_to_complex e (ad e.H.L _ x) = _ := fun x => (map_ad_map (semiconj_submodule e) x).symm
    rw [map_scalar_pow_smul, transform_mul_action, transform_mul_action, k, k, ← phi_mul_vec_compat, show Γ.map (semiconj_submodule e) = _ from a, a, smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, h,
      smul_mul_assoc, mul_smul_comm]
  · rw [transform_mul_action, a, b, map_scalar_pow_smul, det_one_automorphic_torus_weight, smul_mul_smul_comm, i, ← pow_add, two_mul]
  · exact (congrFun₂ a i j).trans (by rw [Matrix.smul_apply, s i j c, smul_zero, map_zero]; rfl)
theorem r_le_f_r {u u'} {a b : Fin e.s.N → ℕ} (h : monotone_predicate_le e.w.V ((p : ℂ) • g))
    (k : g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u * diagonal fun i => (p : e.W) ^ a i) = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u' * diagonal fun i => (p : e.W) ^ b i)) (i) :
    a i ≤ b i + 1 := not_lt.1 fun l => by
  obtain ⟨r, q⟩ := Nat.exists_eq_add_of_lt l
  have := congrFun₂ k i i
  simp only [diagonal_torus_element_root_group_frobenius, diagonal_mul_diagonal, map_diagonal, mul_diagonal, diagonal_apply_eq, map_mul, map_pow, map_natCast, q] at this
  have z := congrArg (semiconj_submodule e) (prod_pow_units u' (e.H.wt i)).mul_inv
  rw [map_mul, map_one] at z
  refine nonunit_iff_valuation_lt_one e.w (mul_mem (mul_mem (h i i) (e.ι (prod_pow_units u (e.H.wt i) * (prod_pow_units u' (e.H.wt i))⁻¹.1)).2) (pow_mem (natCast_mem _ p) r))
    (mul_left_cancel₀ (zeta_eval_pair (p := p) (b i)) ?_)
  change _ * (p * g i i * semiconj_submodule e _ * _ * _) = _
  rw [map_mul]
  linear_combination semiconj_submodule e (prod_pow_units u' (e.H.wt i))⁻¹.1 * this + p ^ b i * z
theorem V_preservation_under_conjugation (w : p_adic_complete_regular p e.W) (ring_int_embedding : 0 < j) (i : g' * g = 1) {ν} (b : ∀ i, |e.H.wt i ⬝ᵥ ν| ≤ 1) (u)
    (h : monotone_predicate_le e.w.V (g * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u * weight_condition_commute_frobenius p e.H ν e.W) ^ j * g')) : monotone_predicate_le e.w.V (g * good_pair_structure_good_pair_approximation ℂ e.H ν 1 * g') := by
  rw [← map_pow_matrix_integrality_p_adic, diagonal_torus_element_root_group_frobenius, weight_condition_commute_frobenius, diagonal_mul_diagonal, diagonal_pow, map_diagonal] at h
  refine proj (u := h) i (fun _ => (e.ι _).2) _ fun i k a a' => ?_
  have := abs_le.1 (b k)
  obtain ⟨c, q⟩ := (isUnit_of_isUnit_mod_p_pow w.2 ((prod_pow_units u (e.H.wt i)).isUnit.pow j).neg (b := (prod_pow_units u (e.H.wt k) * p ^ (1 - e.H.wt k ⬝ᵥ ν).toNat) ^ j -
    prod_pow_units u (e.H.wt i) ^ j) (by
      rw [sub_neg_eq_add, sub_add_cancel]
      exact dvd_pow ((dvd_pow_self _ (by omega)).mul_left _) ring_int_embedding.ne')).exists_left_inv
  exact ⟨semiconj_submodule e c, (e.ι c).2, by
    change _ * (semiconj_submodule e _ - semiconj_submodule e _) = 1
    rw [← map_sub, ← map_mul, ← map_one (semiconj_submodule e), ← q]; simp [a]⟩

variable (F S) in
def abs_bound (α : sq_matrix D.n ℚ) : sq_matrix e.s.N ℂ := matrix_to_complex e F * le_pow_base_bound α * matrix_to_complex e S
theorem transformed_element_V (h : multiplier_structure D D d α) : monotone_predicate_le e.w.V ((d : ℂ) • abs_bound F S α) := by
  rw [abs_bound, ← Matrix.smul_mul, ← Matrix.mul_smul]; exact ((matrix_map_in_v F).mul (scaled_alpha_in_v _ h)).mul (matrix_map_in_v S)
variable (hS : F * S = 1 ∧ ∀ d α, multiplier_structure D D d α → Commute (le_pow_base_bound α) (matrix_to_complex e (S * F)))
include hS
theorem F_S_inverse : matrix_to_complex e F * matrix_to_complex e S = 1 := by rw [← transform_mul_action, hS.1, det_one_automorphic_torus_weight]
theorem right_cancel_map_F (h : g * matrix_to_complex e F = g' * matrix_to_complex e F) : g = g' := by
  simpa only [Matrix.mul_assoc, F_S_inverse hS, mul_one] using congrArg (· * matrix_to_complex e S) h
theorem f_as_rational_function (h : multiplier_structure D D d α) : abs_bound F S α * matrix_to_complex e F = matrix_to_complex e F * le_pow_base_bound α := by
  rw [abs_bound, Matrix.mul_assoc, Matrix.mul_assoc, ← transform_mul_action, hS.2 d α h, transform_mul_action, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F_S_inverse hS, Matrix.one_mul]
theorem transformed_element_multiplicative (h : multiplier_structure D D d α) : abs_bound F S α * abs_bound F S β = abs_bound F S (α * β) := by
  rw [abs_bound.eq_1 F S β, ← Matrix.mul_assoc, ← Matrix.mul_assoc, f_as_rational_function hS h, abs_bound, mul_integral_extension_automorphism_4, Matrix.mul_assoc _ (le_pow_base_bound α)]
theorem transformed_element_inverse (h : multiplier_structure D D d α) : abs_bound F S α * abs_bound F S α⁻¹ = 1 := by rw [transformed_element_multiplicative hS h, right_inv_2 h, abs_bound, one_integral_extension_automorphism, Matrix.mul_one, F_S_inverse hS]
variable (f : frame_structure_pade_approximation_main e F)
include f
theorem element_membership_in_lattice (h : multiplier_structure D D d α) : L.parabolic_automorphism_structure e.H.L (abs_bound F S α) := fun x => right_cancel_map_F hS (by
  have k : ∀ z, le_pow_base_bound α * ad D.L ℂ z = ad D.L ℂ (le_pow_base_bound α *ᵥ z) * le_pow_base_bound α := B.ad_intertwining_map (Rat.castHom ℂ) h.2.1.1
  have r := f.fr.1.2.1
  rw [← e.hH.2.1] at r
  rw [← one_mulVec x, ← F_S_inverse hS, ← mulVec_mulVec, mulVec_mulVec _ (abs_bound F S α), Matrix.mul_assoc, ← r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (abs_bound F S α),
    f_as_rational_function hS h, Matrix.mul_assoc, k, ← Matrix.mul_assoc, r, mulVec_mulVec _ (matrix_to_complex e F), Matrix.mul_assoc])
theorem matrix_entry_in_ring (h : multiplier_structure D D d α) (i j) : abs_bound F S α i j ∈ ackermann_13 e := by
  have a : (matrix_to_complex e F).map e.v.σ.toRingHom = matrix_to_complex e F := by
    conv_rhs => rw [← f.fr.2.1]
    exact Matrix.ext fun i j => (e.hK.1 (F i j).1).symm
  have b : (le_pow_base_bound α).map e.v.σ.toRingHom = le_pow_base_bound α := Matrix.ext fun _ _ => map_ratCast e.v.σ.toRingHom _
  refine ⟨show _ ∈ e.K from ?_, congrFun₂ (right_cancel_map_F (g := (abs_bound F S α).map e.v.σ.toRingHom) (g' := abs_bound F S α) hS ?_) i j⟩
  · simp only [abs_bound, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (F i l).1.2 (SubfieldClass.ratCast_mem _ (α l k))) (S k j).1.2
  conv_lhs => rw [← a, ← Matrix.map_mul, f_as_rational_function hS h, Matrix.map_mul, a, b, ← f_as_rational_function hS h]
theorem evaluate_group_homomorphism_at_point : ∃ u, (diagonal_torus_element_root_group_frobenius e.H u).map e.sigma_on_W = diagonal_torus_element_root_group_frobenius e.H u ∧ (p : ℂ) • (matrix_to_complex e F * le_pow_base_bound e.δ) = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u * weight_condition_commute_frobenius p e.H e.μ e.W) * matrix_to_complex e F := by
  obtain ⟨-, ν, t, ⟨ht, st⟩, l, v⟩ := f.ty1 1 1 ⟨0, ⟨⟨0, positive_d⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩, fun x i l n u v => by
    rw [L.ad_zero_simultaneous_diagonalization_lie, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
    rw [one_integral_extension_automorphism, one_mulVec] at v
    rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, norm_one_is_unit (pow_pos hasDerivAt_product_scaled.pos _), zero_mem _,
    fun x _ => by rw [L.ad_zero_simultaneous_diagonalization_lie, zero_mulVec]⟩
  obtain ⟨τ, t', ⟨ht', -⟩, ⟨-, -, k, -⟩, v'⟩ := f.ty2 1 (-ν) fun i => by rw [dotProduct_neg, abs_neg]; exact l i
  obtain ⟨u, -, rfl⟩ := algebraic_group_decomposition.differential_order.mem_torus_iff_diagonal.1 ht
  obtain ⟨u', -, rfl⟩ := algebraic_group_decomposition.differential_order.mem_torus_iff_diagonal.1 ht'
  rw [pow_one] at k
  rw [one_mul, transform_mul_action] at v
  rw [mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, ← f_as_rational_function hS k, Matrix.mul_assoc, ← Matrix.mul_smul, v, ← Matrix.mul_assoc, transform_mul_action _ F] at v'
  have e1 := right_cancel_map_F hS v'
  have e2 := congrArg (abs_bound F S τ⁻¹ * ·) e1.symm
  simp only [← mul_assoc, mul_eq_one_comm.1 (transformed_element_inverse hS k), one_mul] at e2
  have : diagonal_twist p e.H e.μ 1 ν e.W = (p : e.W) ^ 1 • weight_condition_commute_frobenius p e.H e.μ e.W := by
    rw [weight_condition_commute_frobenius, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => (congrArg _ ?_).trans (pow_add _ _ _))
    have a := r_le_f_r (transformed_element_V k) e1 i
    have b := r_le_f_r (transformed_element_V (inv_integral_extension_automorphism k)) e2 i
    have := abs_le.1 (l i)
    have := abs_le.1 (dot_product_bounded_by_one e.toapprox_condition_A i)
    simp only [dotProduct_add, dotProduct_neg, Nat.cast_one, one_smul] at a b ⊢
    omega
  rw [this, mul_smul_comm, map_scalar_pow_smul, Matrix.smul_mul, two_mul, pow_add, mul_smul, pow_one, pow_one] at v
  exact ⟨u, st, smul_right_injective _ (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero) v⟩
theorem ratio_is_integral {d'} (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' α') (o : renaming_disjoint_prop e.w D α) (o' : renaming_disjoint_prop e.w D α')
    (r : respects_quadratic_scaling e.w.V (matrix_to_complex e F * le_pow_base_bound α) (matrix_to_complex e F * le_pow_base_bound α')) : monotone_predicate_le e.w.V (le_pow_base_bound (α' * α⁻¹)) := by
  obtain ⟨k, -, u, -, -, r⟩ := r.mul (le_pow_base_bound α⁻¹)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, unit_mul_inv_eq_one_sieve_and_relation_foundation h, Matrix.mul_one] at r
  rw [← mul_one (le_pow_base_bound _), ← add_sub_cancel (matrix_to_complex e (S * F)) 1, mul_add, hS.2 _ _ (mul_integral_extension_automorphism_3 h' (inv_integral_extension_automorphism h))]
  refine .add ?_ fun a b => (product_preserves_pade_approximation_main (inv_integral_extension_automorphism h) o' (inverse_transform_preserves_offset h o) (fun i => (1 - matrix_to_complex e (S * F)) i b) ((f.fr.1.2.2.1 _).1
    (funext fun i => ?_))).1 (fun i => is_rational_identity.sub_2 (matrix_map_in_v _) i b) a
  · rw [transform_mul_action, Matrix.mul_assoc, r]; exact (matrix_map_in_v S).mul (u.mul (matrix_map_in_v F))
  · change (matrix_to_complex e F * (1 - matrix_to_complex e (S * F) : sq_matrix D.n ℂ) : symplectic_change_of_basis e) i b = 0
    rw [Matrix.mul_sub, transform_mul_action, ← Matrix.mul_assoc, F_S_inverse hS, Matrix.one_mul, Matrix.mul_one, sub_self]; rfl
theorem inj {d'} (h3 : 3 < p) (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' α') (o : renaming_disjoint_prop e.w D α) (o' : renaming_disjoint_prop e.w D α') (k : semiconj_map p α ∈ unit_approximation_set D p 3)
    (k' : semiconj_map p α' ∈ unit_approximation_set D p 3) (r : respects_quadratic_scaling e.w.V (matrix_to_complex e F * le_pow_base_bound α) (matrix_to_complex e F * le_pow_base_bound α')) : ∃ γ ∈ D.tag_of 3, α' = int_vec_to_rat γ * α := by
  have q : semiconj_map p (α' * α⁻¹) ∈ unit_approximation_set D p 3 := by rw [map_preserves_multiplication_p_adic_valuation_galois_2, ← det_inv_eq_inv_det h]; exact modular_set_mul_closed k' (inverse_in_level_set h3 k)
  obtain ⟨γ, m, z⟩ := lift_to_set_member (p_power_coprime_condition e.w (j := 0) (mul_integral_extension_automorphism_3 h' (inv_integral_extension_automorphism h)) q (by simpa using ratio_is_integral hS f h h' o o' r) (by
    rw [inv_eq_right_inv (algebraic_group_decomposition.differential_order.product_of_inverses (right_inv_2 h') (left_inv_2 h))]
    simpa using ratio_is_integral hS f h' h o' o r.symm)) (by simp) three_pos (abs_le_one_cases h3) q
  exact ⟨γ, m, by rw [← z, mul_assoc, left_inv_2 h, mul_one]⟩
theorem unit_avoidance_subset (w : p_adic_complete_regular p e.W) (K : ∀ A A' : sq_matrix e.s.N (ackermann_13 e), L.parabolic_automorphism_structure e.H.L A → A * A' = 1 →
      monotone_predicate_le (e.w.V.comap (ackermann_13 e).subtype) (A * good_pair_structure_good_pair_approximation _ e.H e.μ 1 * A') → monotone_predicate_le (e.w.V.comap (ackermann_13 e).subtype) (A * good_pair_structure_good_pair_approximation _ e.H (-e.μ) 1 * A') →
      ∃ m m', L.parabolic_automorphism_structure e.H.L m' ∧ m' * m = 1 ∧ m' ∈ algebraic_group_decomposition.approx_condition_A e.H _ (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) ∧ monotone_predicate_le (e.w.V.comap (ackermann_13 e).subtype) (A * m) ∧
        monotone_predicate_le (e.w.V.comap (ackermann_13 e).subtype) (m' * A')) (h : multiplier_structure D D d α) (h1 : multiplier_structure D D (p ^ N) (α * (e.δ ^ N)⁻¹)) (ring_int_embedding : 0 < j)
    (h2 : multiplier_structure D D (p ^ j) (α * e.δ ^ j * α⁻¹)) : ∃ Γ, p_adic_field_data p e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) N Γ ∧ Γ.map e.sigma_on_W = Γ ∧
      respects_quadratic_scaling e.w.V (matrix_to_complex e (Γ * weight_condition_commute_frobenius p e.H e.μ e.W ^ N) * matrix_to_complex e F) ((p : ℂ) ^ (2 * N) • (matrix_to_complex e F * le_pow_base_bound α)) := by
  obtain ⟨u, trace_zero_sl2_subalgebra, dl⟩ := evaluate_group_homomorphism_at_point hS f
  have nat_poly_bound_growth_bound_predicates : ∀ j, (p : ℂ) ^ j • (matrix_to_complex e F * le_pow_base_bound (e.δ ^ j)) = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u * weight_condition_commute_frobenius p e.H e.μ e.W) ^ j * matrix_to_complex e F := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, pow_succ e.δ, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, ← Matrix.smul_mul, ih, Matrix.mul_assoc,
        ← Matrix.mul_smul, dl, pow_succ, Matrix.mul_assoc]
  have pair_four_eq_neg := (power_preserves_relation f.del.1 f.del.2 N).1
  have off_diag_param : matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u⁻¹ * weight_condition_commute_frobenius p e.H (-e.μ) e.W) ^ j * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u * weight_condition_commute_frobenius p e.H e.μ e.W) ^ j = (p : ℂ) ^ (j + j) • 1 := by
    rw [← map_pow_matrix_integrality_p_adic, ← map_pow_matrix_integrality_p_adic, ← transform_mul_action, ← det_one_automorphic_torus_weight, ← map_scalar_pow_smul, smul_one_eq_diagonal]
    simp only [diagonal_torus_element_root_group_frobenius, weight_condition_commute_frobenius, diagonal_mul_diagonal, diagonal_pow]
    refine congrArg (matrix_to_complex e ∘ diagonal) (funext fun i => ?_)
    have := abs_le.1 (dot_product_bounded_by_one e.toapprox_condition_A i)
    rw [Pi.pow_apply, Pi.pow_apply, ← mul_pow, mul_mul_mul_comm, ← Units.val_mul, ← algebraic_group_decomposition.differential_order.prod_pow_units_mul, inv_mul_cancel, ← pow_add, dotProduct_neg,
      show (1 - -(e.H.wt i ⬝ᵥ e.μ)).toNat + (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 2 by omega, ← two_mul, pow_mul]
    simp [prod_pow_units]
  obtain ⟨β, rfl⟩ : ∃ β, α = β * e.δ ^ N := ⟨_, by rw [mul_assoc α, left_inv_2 pair_four_eq_neg, mul_one]⟩
  rw [mul_assoc, right_inv_2 pair_four_eq_neg, mul_one] at h1
  have r := transformed_element_inverse hS h1
  have l := mul_eq_one_comm.1 r
  have one_le_y_x : abs_bound F S β * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u * weight_condition_commute_frobenius p e.H e.μ e.W) ^ j * abs_bound F S β⁻¹ = (p : ℂ) ^ j • abs_bound F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹) := by
    rw [abs_bound.eq_1 F S β⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrix_to_complex e F), ← nat_poly_bound_growth_bound_predicates, Matrix.mul_smul, ← Matrix.mul_assoc,
      f_as_rational_function hS h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_rev, mul_assoc β, pow_mul_comm, ← mul_assoc, mul_assoc β, mul_assoc (e.δ ^ j),
      right_inv_2 pair_four_eq_neg, mul_one, abs_bound, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have y2 : abs_bound F S β * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H u⁻¹ * weight_condition_commute_frobenius p e.H (-e.μ) e.W) ^ j * abs_bound F S β⁻¹ = (p : ℂ) ^ j • abs_bound F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹)⁻¹ :=
    smul_right_injective _ (zeta_eval_pair (p := p) j) (by
      dsimp only
      rw [← mul_one (_ * _ * _), ← transformed_element_inverse hS h2, ← mul_smul_comm, ← smul_mul_assoc, ← one_le_y_x, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (abs_bound F S β),
        l, mul_one, mul_assoc (abs_bound F S β), off_diag_param, mul_smul_comm, mul_one, smul_mul_assoc, r, smul_mul_assoc, one_mul, pow_add, mul_smul])
  have i_two_ge_one := V_preservation_under_conjugation w ring_int_embedding l (dot_product_bounded_by_one e.toapprox_condition_A) u (one_le_y_x ▸ Nat.cast_pow (α := ℂ) p j ▸ transformed_element_V h2)
  have inv_gamma_mul_eq_one := V_preservation_under_conjugation w ring_int_embedding l (fun i => by rw [dotProduct_neg, abs_neg]; exact dot_product_bounded_by_one e.toapprox_condition_A i) u⁻¹ (y2 ▸ Nat.cast_pow (α := ℂ) p j ▸ transformed_element_V (inv_integral_extension_automorphism h2))
  have a1 := Nat.cast_pow (α := ℂ) p N ▸ transformed_element_V (F := F) (S := S) h1
  have a2 := Nat.cast_pow (α := ℂ) p N ▸ transformed_element_V (F := F) (S := S) (inv_integral_extension_automorphism h1)
  have hm := element_membership_in_lattice hS f h1
  rw [mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, ← f_as_rational_function hS h1, Matrix.mul_assoc, two_mul, pow_add, mul_smul, ← Matrix.mul_smul, nat_poly_bound_growth_bound_predicates]
  let s := (ackermann_13 e).subtype.mapMatrix (m := Fin e.s.N)
  obtain ⟨A, a⟩ : ∃ A, s A = abs_bound F S β := ⟨of fun i j => ⟨_, matrix_entry_in_ring hS f h1 i j⟩, rfl⟩
  obtain ⟨A', a'⟩ : ∃ A, s A = abs_bound F S β⁻¹ := ⟨of fun i j => ⟨_, matrix_entry_in_ring hS f (inv_integral_extension_automorphism h1) i j⟩, rfl⟩
  have pm : ∀ ν, good_pair_structure_good_pair_approximation ℂ e.H ν 1 = s (good_pair_structure_good_pair_approximation _ e.H ν 1) := fun ν => ((diagonal_map (map_zero _)).trans (by simp [good_pair_structure_good_pair_approximation, apply_ite])).symm
  rw [← a] at r l i_two_ge_one inv_gamma_mul_eq_one a1 hm ⊢
  rw [← a'] at r l i_two_ge_one inv_gamma_mul_eq_one a2
  rw [pm, ← map_mul, ← map_mul] at i_two_ge_one inv_gamma_mul_eq_one
  obtain ⟨m, m', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := K A A' (integrality_preserved_under_injective_map (ackermann_13 e).subtype.injective hm)
    (Matrix.map_injective (ackermann_13 e).subtype.injective (show s _ = s _ by rw [map_mul, r, map_one])) i_two_ge_one inv_gamma_mul_eq_one
  replace k_leq_R_bound : s m' * s m = 1 := by rw [← map_mul, k_leq_R_bound, map_one]
  replace block_matrix_assembly : monotone_predicate_le e.w.V (s A * s m) := map_mul s A m ▸ block_matrix_assembly
  replace le_two_pow_T : monotone_predicate_le e.w.V (s m' * s A') := map_mul s m' A' ▸ le_two_pow_T
  have fx : ∀ m i j, ((p : ℂ) ^ N • s m) i j ∈ ackermann_13 e := fun m i j => mul_mem (pow_mem (natCast_mem _ p) N) (m i j).2
  obtain ⟨Γ, c1, c2⟩ := toW (fx m') (by have := le_two_pow_T.mul a1; rwa [mul_smul_comm, mul_assoc, l, mul_one] at this)
  obtain ⟨Γ', abs_le_one_cases, -⟩ := toW (fx m) (by have := a2.mul block_matrix_assembly; rwa [smul_mul_assoc, ← mul_assoc, l, one_mul] at this)
  have top_level_sigma_equals_base : diagonal_torus_element_root_group_frobenius e.H u ^ N = diagonal_torus_element_root_group_frobenius e.H (u ^ N) := N.rec (by simp [algebraic_group_decomposition.differential_order.diagonal_one_root_group_frobenius]) fun N ih => by rw [pow_succ, pow_succ, ih, algebraic_group_decomposition.differential_order.diagonal_mul_2]
  refine ⟨Γ * diagonal_torus_element_root_group_frobenius e.H (u ^ N), down_lemma (Γ' := diagonal_torus_element_root_group_frobenius e.H (u ^ N)⁻¹ * Γ') ((algebraic_group_decomposition.map_preserves_algebraic_group_decomposition_4 _ bound_iterated).mul (algebraic_group_decomposition.map_preserves_algebraic_group_decomposition_4 (semiconj_submodule e) (algebraic_group_decomposition.differential_order.diagonal_is_weyl_group_element (u ^ N))))
    (algebraic_group_decomposition.differential_order.product_of_inverses k_leq_R_bound ((transform_mul_action _ _).symm.trans (by rw [algebraic_group_decomposition.differential_order.diagonal_inv, det_one_automorphic_torus_weight]))) (algebraic_group_decomposition.weight_support_mul (fun i j c => ?_) (fun i j c => ?_) (algebraic_group_decomposition.differential_order.cone_closed_under_addition_root_group_frobenius _))
    (by rw [transform_mul_action, c1, smul_mul_assoc]; rfl) (by rw [transform_mul_action, abs_le_one_cases, mul_smul_comm]), ?_, _, _, block_matrix_assembly, le_two_pow_T, ?_, ?_⟩
  · exact (congrArg (ackermann_13 e).subtype (card_le_two_pow_T i j c)).trans (map_zero _)
  · exact (congrArg (semiconj_submodule e) (algebraic_group_decomposition.diagonal_mem_unipotent_submonoid (zero_mem _) _ i j c)).trans (map_zero _)
  · rw [Matrix.map_mul, c2, ← top_level_sigma_equals_base, Matrix.map_pow, trace_zero_sl2_subalgebra]
  · exact algebraic_group_decomposition.differential_order.product_of_inverses k_leq_R_bound l
  · rw [← top_level_sigma_equals_base, mul_assoc Γ, ← Commute.mul_pow (commute_diagonal _ _), transform_mul_action Γ, c1, map_pow_matrix_integrality_p_adic, smul_mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc (s m'), ← Matrix.mul_assoc (_ * s m), mul_assoc, mul_eq_one_comm.1 k_leq_R_bound, mul_one]

end almost_complex_lattice_automorphic.pade_approximation_main.is_pull_family
