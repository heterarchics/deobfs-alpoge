import Proofs.irreducibility_framework
import Proofs.prime_ideal_valuation_2
import Proofs.matrix_independence_factorization
import Proofs.gl_scaling_invariance
import Proofs.valuation_subring_matrix
set_option autoImplicit false

noncomputable section
open MvPolynomial derivation_frame_existence
namespace ideal_saturation_main_theorems.valuation_subring_matrix_properties
variable {N n d a b e e' : ℕ} {L : Type} [Field L] {I I' : Ideal (exponential_map_posdef N L)}

theorem scaling_preserves_valuation_subring_matrix_properties_3 {k : Type} [Field k] (h : entropy_axioms_full n d a b I) {φ : L →+* k} {x : Fin N → k} (o : is_pull_family I φ x) {s : k} (z : s ≠ 0) : is_pull_family I φ (s • x) := by
  refine ⟨smul_ne_zero z o.1, fun f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  obtain ⟨e, he⟩ := (h.cut f).1 hf l
  have : Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} ≤ RingHom.ker (eval₂Hom φ (s • x)) := Ideal.span_le.2 fun g q => by
    show eval₂ φ (s • x) g = 0
    rw [polynomial_pairing.gl_one_section_exists φ s x q.2, o.2 g q.1, mul_zero]
  have q : eval₂ φ (s • x) (X l ^ e * f) = 0 := this he
  rw [eval₂_mul, eval₂_pow, eval₂_X] at q
  exact (mul_eq_zero.1 q).resolve_left (pow_ne_zero _ (mul_ne_zero z hl))

theorem cycle_depth_indicator (vb : valuation_axiom_system) {O : ValuationSubring L} {γ γ' : atom_collection N n a L} {D₁ D₂ c₀ : L} {M : Matrix (Fin N) (Fin N) O}
    (can : exists_good_kahler_form n a b e I γ) (mulvec_injective_cancellation : exists_good_kahler_form n a b e' I' γ') (ex_mem_degree_sum : entropy_axioms_full n d a b I') (hγ : ∀ l S α, (γ l S).coeff α ∈ O)
    (h1 : witt_congruence_pair n a b O D₁ I) (h2 : ∀ (L' : Type) [Field L'] (φ : L →+* L') (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → is_pull_family I' φ x →
      (∀ i, x i ∈ O') → (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D₂) ≤ O'.valuation (eval₂ φ x (γ' l S)))
    (u : ∃ i j, IsUnit (M i j)) (r : simultaneous_vanishing_simultaneous_vanishing_lift e e' I I' γ γ' (RingHom.id L) (M.map O.subtype) c₀) :
    O.valuation (D₂ * D₁ ^ (a * (n + 1) + b)) ≤ O.valuation c₀ := by
  obtain ⟨i, j, u⟩ := u
  obtain ⟨k, _, φ, O', x, hO, o, hx, h1⟩ := h1.2 (fun j => M i j) (fun j => (M i j).2) ⟨j, (O.valuation_eq_one_iff _).1 u⟩
  have mem : ∀ z ∈ O, φ z ∈ O' := fun z h => ValuationSubring.mem_comap.1 (by rw [hO]; exact h)
  obtain ⟨w₀, _, li, sp, -⟩ := can.2 k φ x o.1 o.2
  obtain ⟨w, S, hS, hw⟩ := basis_existence_decomposition.exists_submatrix_one_basis O' li
  obtain ⟨hS', h_independence⟩ := basis_existence_decomposition.ring_hom_preserves_identity_and_independence O'.subtype hS
  have fr : matrix_submodule_retraction I φ x fun i j => O'.subtype (w i j) := ⟨h_independence, by rw [basis_existence_decomposition.bound_span h_independence hw]; exact sp⟩
  obtain ⟨c, -, v⟩ := ((vb N n a e L k γ φ x _).2.2 b I can).2 o fr
  replace r := r k φ x fun i j => O'.subtype (w i j)
  rw [RingHom.comp_id] at r
  obtain ⟨one_le_I1, -, v1⟩ := r o fr
  refine valuation_le_of_comap_le hO ?_
  rw [map_mul φ, map_pow φ]
  refine low vb O' mulvec_injective_cancellation (v1 c v) (fun i j => ?_) (up vb O' can (fun l S α => mem _ (hγ l S α)) o.1 hx hS' v) one_le_I1.1 i h1
    fun s z => h2 k φ O' _ hO (scaling_preserves_valuation_subring_matrix_properties_3 ex_mem_degree_sum one_le_I1 z)
  show ∑ t, φ (M j t) * (w i t : k) ∈ O'
  exact sum_mem fun t _ => mul_mem (mem _ (M j t).2) (w i t).2

open gl_scaling_invariance in
theorem from_avg (pointwise_subset_of_family_eq : subst_operational_identities) (st : saturation_axioms) (mv : gl_action_axioms) (relation_compose : gl_action_preserves_val_axioms) (vb : valuation_axiom_system) (addition_is_invariant : most_zeros_in_height_bound) : unit_scaling_matrix_integrality := by
  intro N n d a b L _ O D I g index_three hD m' n' galois_topology_filter
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e, γ, can, hγ, lo⟩ := galois_topology_filter.1
  obtain ⟨e', γ', mulvec_injective_cancellation, hγ', lo'⟩ := n'.1
  obtain ⟨t, M, hM, outer_measure⟩ := exists_factor_nonzero_map O l g
  obtain ⟨t', M', hM', h_factor_nonzero⟩ := exists_factor_nonzero_map O l g⁻¹
  have m : entropy_axioms_full n d a b (move g I) := (relation_compose N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := addition_is_invariant N n d a b e e' L L (RingHom.id L) _ I γ γ' (scale_gl_by_unit t g) can mulvec_injective_cancellation (by rwa [map_id_ideal_eq_self st m])
    (by rw [map_id_ideal_eq_self st m, map_id_ideal_eq_self st m', move_ideal_invariant_under_scaling pointwise_subset_of_family_eq mv m'])
  obtain ⟨c₁, r'⟩ := addition_is_invariant N n d a b e' e L L (RingHom.id L) I _ γ' γ (scale_gl_by_unit t' g⁻¹) mulvec_injective_cancellation can (by rwa [map_id_ideal_eq_self st m']) (by
    rw [map_id_ideal_eq_self st m, map_id_ideal_eq_self st m', move_ideal_invariant_under_scaling pointwise_subset_of_family_eq mv m, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  have h0 := cycle_depth_indicator vb can mulvec_injective_cancellation m' hγ galois_topology_filter lo' outer_measure (hM ▸ r)
  have h1 := cycle_depth_indicator vb mulvec_injective_cancellation can m hγ' n' lo h_factor_nonzero (hM' ▸ r')
  have pr : (scale_gl_by_unit t' g⁻¹).val * (scale_gl_by_unit t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [scale_gl_by_unit, smul_smul, mul_comm]
  have la : (t' : L) * t ∈ O := by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := evaluation_2 st m l
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  replace r := r k φ
  replace r' := r' k φ
  rw [RingHom.comp_id] at r r'
  obtain ⟨one_le_I1, f1, v1⟩ := r x w o ⟨li, sp⟩
  obtain ⟨one_le_two_pow_nat, f2, v2⟩ := r' _ _ one_le_I1 f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((scale_gl_by_unit t' g⁻¹).val.map φ).mulVec (((scale_gl_by_unit t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have bound_g_by_beta_J := ((vb N n a e L k γ _ x w).2.2 b _ can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e L k γ φ _ _).2.1 one_le_two_pow_nat.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using bound_g_by_beta_J)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  replace q := φ.injective q
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero index_three.ne'
  obtain ⟨z₀, h0⟩ := (O.valuation_le_iff _ _).1 h0
  obtain ⟨z₁, h1⟩ := (O.valuation_le_iff _ _).1 h1
  rw [one_mul] at h0
  rw [one_pow, mul_one] at h1
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t' : L) * (g⁻¹).val i j = M' i j := (congrFun (congrFun hM' i) j).symm
  have phi_preserves_sum_condition : D ^ (a * (n + 1) + b.succ + 1) * (t : L)⁻¹ = z₀ * z₁ * ((t' : L) * t) ^ b * t' := by
    rw [mul_inv_eq_iff_eq_mul₀ t.ne_zero, pow_succ, ← h0]
    rw [pow_succ] at q
    linear_combination (z₀ : L) * z₁ * q - (z₀ : L) * c₀ * h1
  rw [e1, phi_preserves_sum_condition, mul_assoc, e2]
  exact ⟨(M i j).2, mul_mem (mul_mem (mul_mem z₀.2 z₁.2) (pow_mem la b)) (M' i j).2⟩

end ideal_saturation_main_theorems.valuation_subring_matrix_properties

namespace ideal_saturation_main_theorems

theorem auxiliary_data_implies_unit_scaling_integrality : auxiliary_data_spectral_sl2_analytic → unit_scaling_matrix_integrality := fun o => valuation_subring_matrix_properties.from_avg o.subst o.sat o.move o.gl_action_preserves_val o.valuation_axiom_6 o.ratio

end ideal_saturation_main_theorems
