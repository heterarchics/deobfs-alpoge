import Proofs.bruhat_decomposition
import Proofs.discrete_valuation_conjugate_box
import Proofs.root_group_frobenius_2
import Proofs.root_group_representability
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
open Matrix almost_complex_lattice_automorphic.L differential_order
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {Λ Λ' : lie_algebra_basis_structure l} {i j : Fin n} {m ε : ℤ} {β β' ν μ q : Fin l → ℤ}
variable (H Λ) in
def derivation_basis_structure (β : Fin l → ℤ) : Prop := ∃ i j m, weight_pair_condition H i j m β ∧ H.wt i ∈ Λ
theorem derivation_basis_structure.neg_2 (h : derivation_basis_structure H Λ β) : derivation_basis_structure H Λ (-β) := let ⟨i, j, m, c, k⟩ := h; ⟨j, i, m, c.symm, wt_sum_zero_mem_of_mem c.weight_inverse_exists k⟩
variable (H Λ) in
def main_hypothesis_bundle_derivations_valuations_frobenius : AddSubgroup (Fin l → ℤ) where
  carrier := {q | ∃ s : Multiset (Fin l → ℤ), (∀ β ∈ s, derivation_basis_structure H Λ β) ∧ s.sum = q}
  zero_mem' := ⟨0, by simp, rfl⟩
  add_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s + t, fun β h => (Multiset.mem_add.1 h).elim (a β) (c β), by rw [Multiset.sum_add, b, d]⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s.map Neg.neg, Multiset.forall_mem_map_iff.2 fun β h => (a β h).neg_2, by
    rw [Multiset.sum_map_neg', b]⟩
theorem derivation_basis_structure.construct_H_from_e (h : derivation_basis_structure H Λ β) : β ∈ main_hypothesis_bundle_derivations_valuations_frobenius H Λ := ⟨{β}, fun _ k => Multiset.mem_singleton.1 k ▸ h, Multiset.sum_singleton β⟩
variable (σ : Std H)
include σ
theorem weight_dot_product_zero_implies_zero (h : ∑ a, (H.wt a ⬝ᵥ q) ^ 2 = 0) : q = 0 := funext fun k => by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h a (Finset.mem_univ a))
  rwa [e, single_one_dotProduct] at this
theorem subgroup_element_orthogonal_zero (h : q ∈ main_hypothesis_bundle_derivations_valuations_frobenius H Λ) (k : ∀ i, H.wt i ∈ Λ → H.wt i ⬝ᵥ q = 0) : q = 0 := by
  obtain ⟨s, a, e⟩ := h
  suffices ∑ a, H.wt a ⬝ᵥ s.sum * H.wt a ⬝ᵥ q = 0 from weight_dot_product_zero_implies_zero σ (by simpa only [e, sq] using this)
  refine Multiset.sum_induction (fun y => ∑ a, H.wt a ⬝ᵥ y * H.wt a ⬝ᵥ q = 0) s (fun x y b c => by
    simp only [dotProduct_add, add_mul, Finset.sum_add_distrib, b, c, add_zero]) (by simp) fun β h => ?_
  obtain ⟨i, j, m, c, f⟩ := a β h
  have := c.root_string_dot_product_identity q
  rw [k i f, mul_zero] at this
  omega
theorem derivation_basis_structure.zeta_norm_bounds (c : weight_pair_condition H i j m β) (k : H.wt i ∈ Λ) (h : derivation_basis_structure H Λ β') : derivation_basis_structure H Λ (β' - (H.wt i ⬝ᵥ β') • β) := by
  obtain ⟨i', j', m', c', k'⟩ := h
  obtain ⟨a, e⟩ := σ.std_transform_preserves_range c ⟨i', rfl⟩
  have a0 : H.wt a ≠ 0 := fun z => c'.hi_expand (by rw [← c.threshold_count (H.wt i'), ← e, z, map_zero])
  obtain ⟨b, r, ν, d⟩ := σ.sub_module_action_property a0
  refine ⟨a, b, r, ?_, e ▸ σ.submonoid_preserves_lattice (generator_membership c k) k'⟩
  convert d using 1
  refine dotProduct_eq _ _ fun v => ?_
  have := LinearMap.congr_fun (σ.conj (generator_membership c k) c' d e) (algebraic_group_decomposition.zeta_norm_bounds (H.wt i) β v)
  rw [Module.End.mul_apply, Module.End.mul_apply, c.threshold_count, reflection_map_apply_x (H.wt i'), map_sub, map_smul, c.threshold_count, ← e, reflection_map_apply_x (H.wt a),
    sub_right_inj] at this
  rw [dotProduct_comm ν, ← smul_left_injective ℤ a0 this, reduce_dot_product, dotProduct_comm _ v, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, mul_comm]
theorem special_vector_sum_or_zero (c : weight_pair_condition H i j m β) (k : H.wt i ∈ Λ) (h : derivation_basis_structure H Λ β') (f : H.wt i ⬝ᵥ β' < 0) : β + β' = 0 ∨ derivation_basis_structure H Λ (β + β') := by
  have a := derivation_basis_structure.zeta_norm_bounds σ c k h
  obtain ⟨i', j', m', c', k'⟩ := h
  have a' := derivation_basis_structure.zeta_norm_bounds σ c' k' ⟨i, j, m, c, k⟩
  have e := c.root_string_dot_product_identity β'
  have e' := c'.root_string_dot_product_identity β
  have p := c.to_nat_primrec
  have p' := c'.to_nat_primrec
  simp only [mul_comm (H.wt _ ⬝ᵥ β')] at e'
  obtain f1 | f1 : H.wt i ⬝ᵥ β' = -1 ∨ H.wt i ⬝ᵥ β' = -2 := by have := c'.extract_witness_from_existential_bounded_field_degree_framework i; omega
  · exact Or.inr (by simpa only [f1, neg_smul, one_smul, sub_neg_eq_add, add_comm] using a)
  obtain f2 | f2 : H.wt i' ⬝ᵥ β = -1 ∨ H.wt i' ⬝ᵥ β = -2 := by
    have := c.extract_witness_from_existential_bounded_field_degree_framework i'
    have : H.wt i' ⬝ᵥ β < 0 := by_contra fun z => by nlinarith [mul_nonneg p'.le (not_lt.1 z)]
    omega
  · exact Or.inr (by simpa only [f2, neg_smul, one_smul, sub_neg_eq_add] using a')
  refine Or.inl (weight_dot_product_zero_implies_zero σ ?_)
  simp only [dotProduct_add, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [f1] at e
  rw [f2] at e'
  linarith
theorem approximation_extension_special_vectors_and_weights (e0 : 0 < ε) (hq : q ∈ main_hypothesis_bundle_derivations_valuations_frobenius H Λ) (a : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ ν| ≤ ε ∧ (ε ∣ H.wt i ⬝ᵥ ν → H.wt i ∈ Λ'))
    (b : ∀ i, H.wt i ∈ Λ → |H.wt i ⬝ᵥ μ| ≤ ε) (e : ν = μ + ε • q) : ∃ ω ∈ transform_submonoid H Λ', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ μ := by
  obtain ⟨s, h, rfl⟩ := hq
  induction hN : s.card using Nat.strong_induction_on generalizing s ν with
  | _ N ih =>
  subst hN
  rcases s.empty_or_exists_mem with rfl | ⟨β, z⟩
  · exact ⟨1, one_mem _, fun v => by simp [e]⟩
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem z
  obtain ⟨⟨i, j, m, c, k⟩, h⟩ := Multiset.forall_mem_cons.1 h
  by_cases f : ∃ β' ∈ s, H.wt i ⬝ᵥ β' < 0
  · obtain ⟨β', z', f⟩ := f
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem z'
    obtain ⟨h', h⟩ := Multiset.forall_mem_cons.1 h
    rw [Multiset.sum_cons, Multiset.sum_cons, ← add_assoc β] at e
    rcases special_vector_sum_or_zero σ c k h' f with g | g
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a s h (by rwa [g, zero_add] at e) rfl
    · exact ih _ (by simp only [Multiset.card_cons]; omega) a _ (Multiset.forall_mem_cons.2 ⟨g, h⟩)
        (by rwa [Multiset.sum_cons]) rfl
  have f1 : H.wt i ⬝ᵥ ν = ε := by
    have p : 0 ≤ H.wt i ⬝ᵥ s.sum := Multiset.sum_induction (fun y => 0 ≤ H.wt i ⬝ᵥ y) s
      (fun x y b c => dotProduct_add _ x y ▸ add_nonneg b c) (dotProduct_zero _).ge fun β' h => not_lt.1 fun z => f ⟨_, h, z⟩
    have := congrArg (H.wt i ⬝ᵥ ·) e
    simp only [Multiset.sum_cons, dotProduct_add, dotProduct_smul, c.two, smul_eq_mul] at this
    nlinarith [abs_le.1 (a i k).1, abs_le.1 (b i k), mul_nonneg e0.le p]
  have f2 : ∀ v, algebraic_group_decomposition.zeta_norm_bounds (H.wt i) β v ⬝ᵥ ν = v ⬝ᵥ (ν - ε • β) := fun v => by
    rw [reduce_dot_product, f1, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm]
  obtain ⟨ω, p, r⟩ := ih _ (by simp) (ν := ν - ε • β) (fun d g => by
    obtain ⟨d', g'⟩ := σ.std_transform_preserves_range c ⟨d, rfl⟩
    refine ⟨by rw [← f2, ← g']; exact (a d' (g' ▸ σ.submonoid_preserves_lattice (generator_membership c k) g)).1, fun z => (a d g).2 ?_⟩
    rw [dotProduct_sub, dotProduct_smul] at z
    exact (dvd_sub_left (dvd_mul_right _ _)).1 z) s h (by rw [e, Multiset.sum_cons]; module) rfl
  exact ⟨_, mul_mem (generator_membership c ((a i k).2 (f1 ▸ dvd_rfl))) p, fun v => (f2 _).trans (r v)⟩
theorem rational_to_complex_coe (e0 : 0 < ε) (ν) : ∃ η, ∀ i, |H.wt i ⬝ᵥ (ν - ε • η)| ≤ ε := by
  let f := fun η : Fin l → ℤ => (∑ a, (H.wt a ⬝ᵥ (ν - ε • η)) ^ 2).toNat
  have k : ∀ i, H.wt i ⬝ᵥ (ν - ε • Function.argmin f) ≤ ε := fun i => not_lt.1 fun z => by
    obtain ⟨j, m, β, c⟩ := σ.sub_module_action_property (wt_dot_nu_ne_zero_implies_wt_ne_zero (e0.trans z).ne')
    have a := Function.argmin_le f (Function.argmin f + β)
    have b := c.root_string_dot_product_identity (ν - ε • Function.argmin f)
    rw [Int.toNat_le, Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), smul_add, ← sub_sub] at a
    generalize ν - ε • Function.argmin f = y at *
    have : ∑ a, (H.wt a ⬝ᵥ (y - ε • β)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ y) ^ 2 - ε * (2 * ∑ a, H.wt a ⬝ᵥ β * H.wt a ⬝ᵥ y) +
        ε ^ 2 * ∑ a, (H.wt a ⬝ᵥ β) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    nlinarith [mul_pos (mul_pos e0 c.to_nat_primrec) (sub_pos.2 z)]
  refine ⟨_, fun i => abs_le.2 ⟨?_, k i⟩⟩
  obtain ⟨j, e⟩ := weight_inverse_exists σ i
  have := k j
  rw [weight_dot_product_negation e] at this
  omega
omit σ

variable {R : Type} [CommRing R] {A : Subring R} {g g' : sq_matrix n R}
theorem subgroup_element_extension (γ : unit_separated_ring H A) {ω} (h : ω ∈ transform_submonoid H Λ) : ∃ s ∈ G H Λ A, ∃ w, spanning_communicator_condition H w s ∧ ∀ v, w v = ω v := by
  obtain ⟨s, a, w, b, c⟩ := γ.linear_map_lift_to_group_element h
  exact ⟨_, G_map_ring_hom γ.two a, w, fun i j f => congrArg Subtype.val (b i j f), LinearMap.congr_fun c⟩
theorem group_map_ring_hom_preserves_membership {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A')
    (h : g ∈ G H Λ A) : g.map φ ∈ G H Λ A' :=
  (sup_le (t_upper_bound fun ν u p q => show φ.mapMatrix _ ∈ G H Λ A' from phi_map_matrix_commutes φ ν u ▸ differential_order.torus_in_group_G (unit_action_in_T ν (k _ p) (k _ q)))
    (upper_monotone_in_level fun i a b c d => show φ.mapMatrix _ ∈ G H Λ A' from map_x_component φ h2 i c ▸ differential_order.root_elem_in_group_G a b (k _ d)) :
      T H A ⊔ U H A Λ ≤ (G H Λ A').comap (φ.mapMatrix : sq_matrix n R →+* sq_matrix n R')) h
theorem unit_group_map_ring_hom_preserves_membership {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H A Ψ) : g.map φ ∈ U H ⊤ Ψ :=
  upper_monotone_in_level (M := (U H ⊤ Ψ).comap φ.mapMatrix) (fun i a b c _ => show φ.mapMatrix _ ∈ U H ⊤ Ψ from
    map_x_component φ h2 i c ▸ differential_order.root_elem_in_unipotent a b trivial) h
theorem group_membership_with_weight_condition [IsLocalRing A] (γ : unit_separated_ring H A) (δ : graded_hopf_algebra_structure H A) (h : g ∈ G H Λ A) (k : ∀ a b, H.wt a ⬝ᵥ ν ≠ H.wt b ⬝ᵥ ν → g a b = 0) :
    g ∈ G H (weight_ker_subgroup Λ ν) A := by
  have γ' := (δ.map A.subtype).tohypothesis_structure_nonzero_weights
  have : Nontrivial R := A.subtype_injective.nontrivial
  obtain ⟨u, a, m, b, u', c, e⟩ := δ.theta_proportionality (fun _ _ => γ.at_2 δ) (ν := ν) h fun a b f r _ => by
    rw [k a b (by rw [sub_dotProduct] at f; omega), zero_mul]
    exact zero_ne_one
  obtain ⟨w, d, e'⟩ := U_has_inverses γ' a
  have s : ∀ {M : sq_matrix n R}, M ∈ approx_condition_A H R (weight_ker_subgroup Λ ν) → ∀ {y ρ}, y ∈ p_adic_field_data H Λ A ρ → ρ = ν ∨ ρ = -ν →
      (y - 1) * M ∈ approx_condition_A H R {v | v ⬝ᵥ ν ≠ 0} ∧ M * (y - 1) ∈ approx_condition_A H R {v | v ⬝ᵥ ν ≠ 0} := fun p y ρ r t => by
    have := ((graded_piece_characterization γ').1 (subset_ring_inclusion r)).2
    have z : ∀ v ∈ tower_10_pow_100 Λ ρ 0, v ⬝ᵥ ν ≠ 0 := fun v f z => by
      rcases t with rfl | rfl <;> simpa [z] using f.2
    exact ⟨weight_support_mul this p fun v f w f' => by simpa [add_dotProduct, (membership_characterization_root_group_frobenius.1 f').2] using z v f,
      weight_support_mul p this fun w f' v f => by simpa [add_dotProduct, (membership_characterization_root_group_frobenius.1 f').2] using z v f⟩
  have g_at_base : g ∈ approx_condition_A H R (weight_ker_subgroup Λ ν) := fun i j f => by_contra fun z => f (membership_characterization_root_group_frobenius.2 ⟨by_contra fun y => z (G_subset h i j y), by
    rw [sub_dotProduct, sub_eq_zero]; exact by_contra fun y => z (k i j y)⟩)
  have := projection_zero_index (sub_mem g_at_base (G_subset b)) (show g - m ∈ approx_condition_A H R {v | v ⬝ᵥ ν ≠ 0} from by
    convert sub_mem (s (G_subset b) c (.inl rfl)).2 (s g_at_base d (.inr rfl)).1 using 1
    rw [sub_mul, mul_sub, show w * g = m * u' by rw [e, mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e', one_mul]]
    noncomm_ring) fun v f z => z (membership_characterization_root_group_frobenius.1 f).2
  exact sub_eq_zero.1 this ▸ b
end almost_complex_lattice_automorphic.algebraic_group_decomposition.special_vectors_and_weights
