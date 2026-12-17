module
public import Proofs.modular_form_fourier
public import Proofs.weierstrass_p_equivariance
public import Proofs.alg_closed_field_iso
public import Proofs.galois_descent_invariant
public import Proofs.weierstrass_p_differential
public import Proofs.field_aut_extends_complex

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace modular_forms_core.C

theorem gen_sub_iterate {K : Type} [Field K] (ι : K →+* ℂ) :
    ∃ f : AlgebraicClosure K →+* ℂ, f.comp (algebraMap K _) = ι := by
  let := ι.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    RingHom.ext (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes⟩

theorem ext : Ext := fun K _ _ ι => ⟨exists_ring_equiv_conjugating_embeddings ι, fun z h => by
  obtain ⟨f, rfl⟩ := gen_sub_iterate ι
  obtain ⟨y, rfl⟩ := modular_form_sl2z_action.main_implication_framework.bounded_orbit_implies_in_algebraic_closure f z {z} (Set.finite_singleton z)
    fun σ s => h σ fun x => s _
  obtain ⟨x, rfl⟩ := fixed_element_is_rational (x := y) fun g => by
    obtain ⟨σ, s⟩ := modular_form_sl2z_action.main_implication_framework.algebraic_closure_aut_extends_to_complex f g
    exact f.injective ((s y).symm.trans (h σ fun x => by simp [s]))
  exact ⟨x, rfl⟩⟩

theorem weierstrassP_lattice_periodic {L : PeriodPair} {z w : ℂ} (h : z - w ∈ L.lattice) : L.weierstrassP z = L.weierstrassP w := by
  simpa using L.weierstrassP_add_coe w ⟨_, h⟩

theorem weierstrassP_ring_hom_compatibility (σ : ℂ →+* ℂ) {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : period_pair_matches_invariants W L)
    (hM : period_pair_matches_invariants (W.map σ) M) {t u : ℂ}
    (h : weierstrass_point_map (W.map σ) M u = affine_point_map_field_hom σ (weierstrass_point_map W L t)) :
    (t ∈ L.lattice ↔ u ∈ M.lattice) ∧ (t ∉ L.lattice → M.weierstrassP u = σ (L.weierstrassP t)) := by
  have hF := weierstrass_p_main_result
  have k : t ∈ L.lattice ↔ u ∈ M.lattice := by
    rw [← kernel_equals_lattice hF hL, ← kernel_equals_lattice hF hM, h]
    exact (map_eq_zero_iff (point_map_of_curve_eq σ rfl) (point_map_injective_valuation_height_bounds_5_3 σ rfl)).symm
  refine ⟨k, fun ht => ?_⟩
  obtain ⟨h₁, e₁⟩ := nonzero_image_off_lattice hF hL ht
  obtain ⟨h₂, e₂⟩ := nonzero_image_off_lattice hF hM (k.not.1 ht)
  rw [e₁, e₂] at h
  simp only [affine_point_map_field_hom] at h
  injection h with hx
  simp only [weierstrass_x_coord_valuation_height_bounds_5_2, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem energy_vector (σ : ℂ →+* ℂ) {L₁ L₂ M₁ M₂ : PeriodPair} (a₂ : M₁.g₂ = σ L₁.g₂) (a₃ : M₁.g₃ = σ L₁.g₃)
    (b₂ : M₂.g₂ = σ L₂.g₂) (b₃ : M₂.g₃ = σ L₂.g₃) {β : ℂ} (h_beta : β ≠ 0)
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) : (∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice) ∧
    ∀ z ∉ L₁.lattice, ∀ u ∉ M₁.lattice, M₁.weierstrassP u = σ (L₁.weierstrassP z) →
      (β * z ∈ L₂.lattice ↔ σ β * u ∈ M₂.lattice) ∧
      (β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * u) = σ (L₂.weierstrassP (β * z))) := by
  have hF := weierstrass_p_main_result
  let W : WeierstrassCurve ℂ := ⟨0, 0, 0, -L₁.g₂ / 4, -L₁.g₃ / 4⟩
  have hL : period_pair_matches_invariants W L₁ := by
    constructor <;> simp [W, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring
  have hM : period_pair_matches_invariants (W.map σ) M₁ :=
    ⟨by rw [a₂, hL.1, W.map_c₄, map_div₀, map_ofNat], by rw [a₃, hL.2, W.map_c₆, map_div₀, map_ofNat]⟩
  obtain ⟨L', hL', c₂, c₃, -⟩ := period_pair_scaling_existence L₂ h_beta
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp (L := L₁) (L' := L') fun ω hω => (hL' ω).2 (hβ ω hω)
  obtain ⟨M', s', hs', e, he⟩ := weierstrass_p_finset_equiv hF σ hL hM hs
  have h_prime_order := (map_ne_zero σ).2 h_beta
  obtain ⟨M₃, h_m3_exists, d₂, d₃, -⟩ := period_pair_scaling_existence M₂ h_prime_order
  have hM' : ∀ z, z ∈ M'.lattice ↔ σ β * z ∈ M₂.lattice := fun z => by
    rw [← h_m3_exists, lattice_eq_of_g2_g3 (L := M') (L' := M₃)]
    · rw [d₂, b₂, ← map_pow, ← map_mul, ← c₂, g2_shift_formula hs', g2_shift_formula hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂]
    · rw [d₃, b₃, ← map_pow, ← map_mul, ← c₃, g3_shift_formula hs', g3_shift_formula hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂, a₃]
  have m : ∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice := fun ω h => (hM' ω).1 (hs'.1 h)
  refine ⟨m, fun z hz u hu h => ?_⟩
  obtain ⟨z', hz'⟩ := surjective_affine_map hF hM (affine_point_map_field_hom σ (weierstrass_point_map W L₁ z))
  have P0 := weierstrassP_ring_hom_compatibility σ hL hM hz'
  have tree_truncation_data := fun t : s => weierstrassP_ring_hom_compatibility σ hL hM (t := z - t) (u := z' - e t) (by
    refine (map_sub (add_monoid_hom_to_points hF hM) _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (map_sub (add_monoid_hom_to_points hF hL) _ _)).symm
    refine Eq.trans ?_ (map_sub (affine_point_add_equiv σ) _ _).symm
    exact congrArg₂ _ hz' (he t).2)
  have ker : β * z ∈ L₂.lattice ↔ σ β * z' ∈ M₂.lattice := by
    rw [← hL', ← hM']
    constructor
    · intro k
      obtain ⟨t, ht, k⟩ := (hs.2.2.2 z k).resolve_left hz
      simpa using add_mem (hs'.1 ((tree_truncation_data ⟨t, ht⟩).1.1 k)) (hs'.2.1 _ (e ⟨t, ht⟩).2).1
    · intro k
      obtain ⟨t', ht, k⟩ := (hs'.2.2.2 z' k).resolve_left (P0.1.not.1 hz)
      obtain ⟨t, r⟩ := e.surjective ⟨t', ht⟩
      simpa using add_mem (hs.1 ((tree_truncation_data t).1.2 (by rwa [r]))) (hs.2.1 _ t.2).1
  have val : β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * z') = σ (L₂.weierstrassP (β * z)) := fun k => by
    have Q := fun t : s => (tree_truncation_data t).2 fun h => k ((hL' z).1 (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1))
    rw [(weierstrass_p_scaled_by_lattice_isogeny h_prime_order hM' hs' z').1, (weierstrass_p_scaled_by_lattice_isogeny h_beta hL' hs z).1,
      ← Finset.sum_coe_sort s', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, P0.2 hz, Q, fun t => (he t).1]
  rcases (hF M₁).2 u hu z' (P0.1.not.1 hz) (h.trans (P0.2 hz).symm) with k | k <;> have k := m _ k
  · rw [mul_sub] at k
    exact ⟨ker.trans ⟨fun a => by simpa using add_mem k a, fun a => by simpa using sub_mem a k⟩,
      fun a => (weierstrassP_lattice_periodic k).trans (val a)⟩
  · rw [mul_add] at k
    exact ⟨ker.trans ⟨fun a => by simpa using sub_mem k a, fun a => by simpa using sub_mem k a⟩,
      fun a => (weierstrassP_lattice_periodic (w := -(σ β * z')) (by simpa using k)).trans ((M₂.weierstrassP_neg _).trans (val a))⟩

def scaled_y0 (τ : ℍ) (w : Fin 2 → ℤ) : ℂ := w 0 - w 1 * τ
def lattice_scaling_condition (β : ℂ) (X : int_matrix_2x2) (τ τ' : ℍ) : Prop := ∀ w, β * scaled_y0 τ w = scaled_y0 τ' (X *ᵥ w)

variable {τ τ' : ℍ} {X : int_matrix_2x2} {β : ℂ}

theorem mem_lattice_iff_integer_pair {z : ℂ} : z ∈ (period_pair_from_tau τ).lattice ↔ ∃ w, scaled_y0 τ w = z :=
  PeriodPair.mem_lattice.trans ⟨fun ⟨m, n, e⟩ => ⟨![m, -n], by simpa [scaled_y0, period_pair_from_tau] using e⟩,
    fun ⟨w, e⟩ => ⟨w 0, -w 1, by simpa [scaled_y0, period_pair_from_tau, sub_eq_add_neg] using e⟩⟩

theorem lattice_element_injective_weierstrass_lattice_galois {w w' : Fin 2 → ℤ} (h : scaled_y0 τ w = scaled_y0 τ w') : w = w' := by
  have a : w 1 = w' 1 := by simpa [scaled_y0, τ.im_ne_zero] using congrArg Complex.im h
  have b : w 0 = w' 0 := by simpa [scaled_y0, a] using h
  exact funext (Fin.forall_fin_two.2 ⟨b, a⟩)

theorem lattice_scaling_condition.mem_2 (h : lattice_scaling_condition β X τ τ') : ∀ ω ∈ (period_pair_from_tau τ).lattice, β * ω ∈ (period_pair_from_tau τ').lattice := fun ω k => by
  obtain ⟨w, rfl⟩ := mem_lattice_iff_integer_pair.1 k
  exact mem_lattice_iff_integer_pair.2 ⟨_, (h w).symm⟩

theorem relation_implies_lattice_scaling (h : perm_preserves_agreement_sets X τ τ') : ∃ β ≠ 0, lattice_scaling_condition β X τ τ' := by
  refine ⟨scaled_y0 τ' ![X 0 0, X 1 0], fun z => ?_, fun w => ?_⟩
  · have := lattice_element_injective_weierstrass_lattice_galois (w' := 0) (z.trans (by simp [scaled_y0]))
    have a : X 0 0 = 0 := congrFun this 0
    have b : X 1 0 = 0 := congrFun this 1
    simpa [det_fin_two, a, b] using h.1
  · simp [scaled_y0, mulVec, dotProduct]
    linear_combination (-w 1 : ℂ) * h.2

theorem lattice_scaling_existence_weierstrass_lattice_galois (h_beta : β ≠ 0) (h : ∀ ω ∈ (period_pair_from_tau τ).lattice, β * ω ∈ (period_pair_from_tau τ').lattice) :
    ∃ X, perm_preserves_agreement_sets X τ τ' ∧ lattice_scaling_condition β X τ τ' := by
  obtain ⟨a, idempotent_commutes_with_a⟩ := mem_lattice_iff_integer_pair.1 (h _ (mem_lattice_iff_integer_pair.2 ⟨![1, 0], rfl⟩))
  obtain ⟨b, matrix_dim⟩ := mem_lattice_iff_integer_pair.1 (h _ (mem_lattice_iff_integer_pair.2 ⟨![0, 1], rfl⟩))
  simp [scaled_y0] at idempotent_commutes_with_a matrix_dim
  refine ⟨!![a 0, b 0; a 1, b 1], ⟨?_, ?_⟩, fun w => ?_⟩
  · have a1 := congrArg Complex.re idempotent_commutes_with_a
    have a2 := congrArg Complex.im idempotent_commutes_with_a
    have exponential_size_bound := congrArg Complex.re matrix_dim
    have product_le_exponential := congrArg Complex.im matrix_dim
    simp at a1 a2 exponential_size_bound product_le_exponential
    have k : ((a 0 : ℝ) * b 1 - b 0 * a 1) * τ'.im = Complex.normSq β * τ.im := by
      rw [Complex.normSq_apply]
      linear_combination (b 1 * τ'.im) * a1 - β.re * product_le_exponential - (a 1 * τ'.im) * exponential_size_bound + (β.re * τ.re - β.im * τ.im) * -a2
    have := (mul_pos_iff_of_pos_right τ'.im_pos).1 (k ▸ mul_pos (Complex.normSq_pos.2 h_beta) τ.im_pos)
    simpa [det_fin_two] using (by exact_mod_cast this : (0 : ℤ) < a 0 * b 1 - b 0 * a 1)
  · simp
    linear_combination (τ : ℂ) * idempotent_commutes_with_a + matrix_dim
  · simp [scaled_y0, mulVec, dotProduct]
    linear_combination (-w 0 : ℂ) * idempotent_commutes_with_a - w 1 * matrix_dim

variable {N : ℕ} [NeZero N]

theorem lattice_membership_mod_n {w : Fin 2 → ℤ} : scaled_y0 τ w / N ∈ (period_pair_from_tau τ).lattice ↔ ∀ i, (w i : ZMod N) = 0 := by
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  simp only [mem_lattice_iff_integer_pair, eq_div_iff this, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨v, e⟩ i => ⟨v i, ?_⟩, fun h => ?_⟩
  · rw [← lattice_element_injective_weierstrass_lattice_galois (τ := τ) (w := (N : ℤ) • v) (w' := w) (by rw [← e]; simp [scaled_y0]; ring)]; simp
  · choose v boolean_component_weight using h
    exact ⟨v, by simp [scaled_y0, boolean_component_weight]; ring⟩

omit [NeZero N] in
theorem formula_weierstrass_lattice_galois (a : Fin 2 → ZMod N) : lattice_point_from_zmod_pair N a τ = scaled_y0 τ (fun i => (a i).val) / N := by
  simp only [lattice_point_from_zmod_pair, scaled_y0, Int.cast_natCast]

theorem lattice_iff_zero {a : Fin 2 → ZMod N} : lattice_point_from_zmod_pair N a τ ∈ (period_pair_from_tau τ).lattice ↔ a = 0 := by
  simp [formula_weierstrass_lattice_galois, lattice_membership_mod_n, funext_iff]

theorem lattice_scaling_condition.point_to_local_hom (h : lattice_scaling_condition β X τ τ') (a : Fin 2 → ZMod N) :
    (β * lattice_point_from_zmod_pair N a τ ∈ (period_pair_from_tau τ').lattice ↔ subgroup_map N X *ᵥ a = 0) ∧
      (period_pair_from_tau τ').weierstrassP (β * lattice_point_from_zmod_pair N a τ) = weierstrass_p_at_lattice_point N (subgroup_map N X *ᵥ a) τ' := by
  have k : β * lattice_point_from_zmod_pair N a τ - lattice_point_from_zmod_pair N (subgroup_map N X *ᵥ a) τ' ∈ (period_pair_from_tau τ').lattice := by
    have s : ∀ v w, scaled_y0 τ' v - scaled_y0 τ' w = scaled_y0 τ' (v - w) := fun v w => by simp [scaled_y0]; ring
    rw [formula_weierstrass_lattice_galois, formula_weierstrass_lattice_galois, ← mul_div_assoc, h, ← sub_div, s, lattice_membership_mod_n]
    simp [mulVec, dotProduct]
  exact ⟨Iff.trans ⟨fun a => by simpa using sub_mem a k, fun a => by simpa using add_mem k a⟩ lattice_iff_zero, weierstrassP_lattice_periodic k⟩

end modular_forms_core.C
