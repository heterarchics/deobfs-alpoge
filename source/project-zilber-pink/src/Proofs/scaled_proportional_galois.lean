import Proofs.galois_valuation_subring
import Proofs.graded_algebra_evaluation

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.W
namespace extended_structure_polynomial_ring_hom_triangulation
open MvPolynomial Set Function almost_complex_lattice_automorphic.existence_large_set almost_complex_lattice_automorphic.arithmetic_galois_representation_data Matrix
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {a : galois_representation_data} {k j w e N : ℕ} {f g f' g' : a.H} {S : extended_structure_polynomial_ring_hom_triangulation a k} {x x' z z' : S.F} {κ : Type} [Fintype κ] {θ : κ → a.H} {v : κ → S.F}
  {π : S.F →+* S.F} {Γ : Subgroup a.G} {σ : ℂ ≃+* ℂ} {Λ : ℕ → Subgroup a.G} {ℛ : ℕ → a.Y → a.Y → Prop}

theorem identity_map_ofReal {𝒯} (b : a.strong_group_action_data Γ w θ 𝒯) (u : ∀ i, S.is_valuation_weight_element w (v i) (θ i)) (hk : k = w * (e + 1)) {χ} (hχ : ∀ c, c ∈ χ ↔
    c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l) [Fintype (Fin (e + 1) → κ)] :
    good_point_struct (fun I : Fin (e + 1) → κ => ∏ l, θ (I l)) (fun I => ∏ l, v (I l)) Γ (Fintype.card κ + 1) χ := by
  classical
  have cn : ∀ i l, ∏ r : Fin (e + 1), θ (Fin.cons (α := fun _ => κ) i (fun _ => l) r) = θ i * θ l ^ e := fun i l => by
    simp [Fin.prod_univ_succ]
  refine ⟨fun I => ?_, ⟨b.op.1, b.idx⟩, fun I γ m => ?_, fun j f m => ?_, b.free, b.embed_to_r_vector, fun y => ?_,
    ⟨Nat.succ_pos _, fun c m => ((hχ c).1 m).1⟩, fun y => ?_, fun x ⟨c, m, n⟩ r => ?_⟩
  · rw [is_valuation_weight_element, map_prod, Finset.prod_congr rfl fun l _ => u (I l), mul_one, congrArg (S.ω ^ ·) hk]
    simp [Finset.prod_mul_distrib, pow_mul]
  · exact Eq.trans (by simp [hk, Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun l _ => approx_component b.tocartan_matrix_condition (I l) γ m)
  · obtain ⟨P, p, rfl⟩ := (b.full (j * (e + 1)) f).1 (by convert m using 1; rw [hk]; ring)
    exact (deriv_coefficient_vanishing p).imp fun Q q => ⟨q.1, (q.2 _ θ).symm⟩
  · obtain ⟨I, n⟩ := b.wz y
    rw [map_mul, mul_ne_zero_iff] at n
    have z : θ (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
    choose t ht using S.proportional_entries_from b.tocartan_matrix_condition z
    refine ⟨fun i => Fin.cons (I i) fun _ => I 0, by simp [cn, n.1, -map_prod], ?_⟩
    rw [show a.taylor_determinant _ = (θ (I 0) ^ e) ^ (a.n + 1) * a.taylor_determinant (θ ∘ I) from S.inj (by
      rw [S.vandermonde_like_identity (u := fun i => t (I i)) (by simp [cn, z]) fun i => by simp only [Function.comp_apply, cn, map_mul, ← ht (I i), mul_assoc],
        map_mul, S.vandermonde_like_identity (f := θ ∘ I) z fun i => ht (I i)]
      simp only [Function.comp_apply, cn, map_mul, map_pow]
      ring)]
    simp [n.1, n.2]
  · obtain ⟨A, m, n⟩ := b.model.Z_F_family y trivial
    obtain ⟨l, n'⟩ := ne_iff.1 (b.model.ne y trivial)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (A.card_le_univ.trans (Nat.le_add_right _ 1))
    refine ⟨∑ i ∈ A, Finsupp.single (fun _ => i) 1 + Finsupp.single (fun _ => l) r, (hχ _).2
      ⟨by simp [hr], A, m, fun i h => ⟨fun _ => i, Finsupp.mem_support_iff.2 fun z => ?_, 0, rfl⟩⟩, fun I h => ?_⟩
    · rw [Finsupp.add_apply, Nat.add_eq_zero_iff, Finsupp.finsetSum_apply, Finset.sum_eq_zero_iff] at z
      simpa using z.1 i h
    obtain h | h := Finset.mem_union.1 (Finsupp.support_add h)
    · obtain ⟨i, h, h'⟩ := Finsupp.mem_support_finsetSum _ h
      simpa [Finset.mem_singleton.1 (Finsupp.support_single_subset h')] using Finset.prod_ne_zero_iff.1 n i h
    · simpa [Finset.mem_singleton.1 (Finsupp.support_single_subset h)] using n'
  obtain ⟨d, A, m, q⟩ := (hχ c).1 m
  obtain ⟨I, h⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 from fun z => by simp [z] at d)
  have hp : ∀ α : Fin (e + 1) → Fin (e + 1) → κ, (∏ i, MvPolynomial.X (α i) : MvPolynomial _ ℂ).IsHomogeneous (e + 1) :=
    fun α => by simpa using IsHomogeneous.prod .univ (fun i => MvPolynomial.X (α i)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _
  have nat_literal_bound : ∀ α β : Fin (e + 1) → Fin (e + 1) → κ, ∏ i, ∏ l, θ (α i l) = ∏ i, ∏ l, θ (β i l) → ∏ i, x (α i) = ∏ i, x (β i) :=
    fun α β t => by simpa [sub_eq_zero] using r _ _ ((hp α).sub (hp β)) (by simpa [sub_eq_zero] using t)
  have x0 := pow_ne_zero e (Finset.prod_ne_zero_iff.1 ((nat_literal_bound (fun i _ => I i) (fun _ => I) Finset.prod_comm).trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => n I h)) 0 (Finset.mem_univ _))
  have r2 : ∀ J, ∏ i, x (Fin.cons (J i) fun _ => I 0) = x J * x (fun _ => I 0) ^ e := fun J =>
    (nat_literal_bound _ (Fin.cons J fun _ _ => I 0) (by
      rw [Fin.prod_univ_succ (fun i => ∏ l, θ (Fin.cons (α := fun _ => Fin (e + 1) → κ) J (fun _ _ => I 0) i l))]
      simp [cn, Finset.prod_mul_distrib, ← pow_mul, mul_comm])).trans (by simp [Fin.prod_univ_succ])
  have x1 := fun J (t : J ∈ c.support) i => Finset.prod_ne_zero_iff.1 ((r2 J).trans_ne (mul_ne_zero (n J t) x0)) i
    (Finset.mem_univ _)
  obtain ⟨y, -, s, s0, t⟩ := b.model.image (fun i => x (Fin.cons i fun _ => I 0)) (ne_iff.2 ⟨_, x1 I h 0⟩)
    ⟨A, m, Finset.prod_ne_zero_iff.2 fun l t => by
      obtain ⟨J, t', i, rfl⟩ := q l t
      exact x1 J t' i⟩ fun j P p t => (aeval_rename _ _ _).symm.trans (r j _ p.rename_isHomogeneous (by
      rw [aeval_rename, comp_def]
      simp only [cn]
      rw [aeval_scaled_homogeneous_subring_filter_adjoin p, eval_constant_coeff fun y => (comp_aeval_apply θ (a.ev y) P).trans (t y trivial), zero_mul]))
  refine ⟨(Units.mk0 _ (div_ne_zero (pow_ne_zero (e + 1) s0) x0), y), fun J => mul_right_cancel₀ x0 ?_⟩
  rw [← r2, Finset.prod_congr rfl fun i _ => congrFun t (J i), pow_one, mul_assoc]
  exact Eq.trans (by simp [Finset.prod_mul_distrib, mul_comm]) (congrArg _ (div_mul_cancel₀ _ x0).symm)

def structure_morphism_data (σ : ℂ ≃+* ℂ) (ℛ : a.Y → a.Y → Prop) (f g f' g' : a.H) : Prop :=
  ∀ y y', ℛ y y' → ∃ c, c ≠ 0 ∧ a.ev y' f' = c * σ (a.ev y f) ∧ a.ev y' g' = c * σ (a.ev y g)
def respects_quadratic_scaling (σ : ℂ ≃+* ℂ) (ℛ : ℕ → a.Y → a.Y → Prop) (x x' : S.F) : Prop := ∃ N, 0 < N ∧ ∃ f g f' g', g ≠ 0 ∧ g' ≠ 0 ∧
  S.ψ x * S.ι g = S.ι f ∧ S.ψ x' * S.ι g' = S.ι f' ∧ structure_morphism_data σ (ℛ N) f g f' g'
theorem ring_equiv_symm_solve {c s t : ℂ} (n : c ≠ 0) (h : s = c * σ t) : t = σ.symm c⁻¹ * σ.symm s := by
  rw [← map_mul, h, inv_mul_cancel_left₀ n, σ.symm_apply_apply]
theorem respects_quadratic_scaling.symm (h : respects_quadratic_scaling σ ℛ x x') : respects_quadratic_scaling σ.symm (fun N => flip (ℛ N)) x' x :=
  let ⟨N, n, f, g, f', g', p, q, r, s, t⟩ := h
  ⟨N, n, f', g', f, g, q, p, s, r, fun y' y u => (t y y' u).elim fun c u => ⟨_, by simp [u.1], ring_equiv_symm_solve u.1 u.2.1, ring_equiv_symm_solve u.1 u.2.2⟩⟩
theorem ring_equiv_preserves_set (σ : ℂ ≃+* ℂ) {c : ℂ} (h : c ∈ algebraic_closure_Q_in_C) : σ c ∈ algebraic_closure_Q_in_C :=
  mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem algebra_map_scaled_proportional (c : algebraic_closure_Q_in_C) : respects_quadratic_scaling (S := S) σ ℛ (algebraMap algebraic_closure_Q_in_C _ c) (algebraMap algebraic_closure_Q_in_C _ ⟨_, ring_equiv_preserves_set σ c.2⟩) :=
  ⟨1, one_pos, _, 1, _, 1, one_ne_zero, one_ne_zero, by simpa [is_valuation_weight_element] using (S.algebra_map_mul_zero_is_kth_power c).symm,
    by simpa [is_valuation_weight_element] using (S.algebra_map_mul_zero_is_kth_power ⟨_, ring_equiv_preserves_set σ c.2⟩).symm, fun _ _ _ => ⟨1, one_ne_zero, by simp, by simp⟩⟩
variable (m : a.structure_special_element_closure_congruence σ Λ ℛ)
include m
theorem with_flipped_relation : a.structure_special_element_closure_congruence σ.symm Λ fun N => flip (ℛ N) := ⟨m.cof, fun N n => ⟨(m.tot N n).2.1, (m.tot N n).1, fun y' y u =>
  ((m.tot N n).2.2 y y' u).imp_left Iff.symm⟩, fun N n => by
    obtain ⟨w, r, θ, B, b, d, p⟩ := m.lin N n
    refine ⟨w, r, θ, σ.symm.toRingHom.mapMatrix B⁻¹, b, by rw [← RingHom.map_det]; simp [d], fun y' y u => ?_⟩
    obtain ⟨c, c0, t⟩ := p y y' u
    refine ⟨σ.symm c⁻¹, by simp [c0], _root_.funext fun i => ring_equiv_symm_solve c0 ?_⟩
    have := congrFun (congrArg (B⁻¹ *ᵥ ·) t) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, mulVec_smul] at this
    simpa [mulVec, dotProduct] using this⟩
theorem relation_respects_ring_ops (h : respects_quadratic_scaling σ ℛ x x') (n : 0 < N) (p : S.ψ x * S.ι g = S.ι f) (t : structure_morphism_data σ (ℛ N) f g f' g') :
    S.ψ x' * S.ι g' = S.ι f' := by
  obtain ⟨L, l, f₁, g₁, f₂, g₂, -, q, r, s, t'⟩ := h
  have e : f₁ * g = f * g₁ := S.inj (by rw [map_mul, map_mul, ← p, ← r]; ring)
  refine mul_right_cancel₀ (S.spectrum_ncard q) ?_
  rw [mul_right_comm, s, ← map_mul, ← map_mul]
  refine congrArg _ (sub_eq_zero.1 (eval_constant_coeff fun y' => ?_))
  obtain ⟨y, u⟩ := (m.tot _ (mul_pos n l)).2.1 y'
  replace u := ((m.tot _ (mul_pos n l)).2.2 y y' u).2
  obtain ⟨c, -, c1, c2⟩ := t y y' (u _ (dvd_mul_right _ _))
  obtain ⟨d, -, d1, d2⟩ := t' y y' (u _ (dvd_mul_left _ _))
  have := congrArg (fun f => σ (a.ev y f)) e
  simp only [map_mul, map_sub, c1, c2, d1, d2] at this ⊢
  linear_combination c * d * this
theorem relation_functional (h : respects_quadratic_scaling σ ℛ x x') (h' : respects_quadratic_scaling σ ℛ x z') : x' = z' :=
  let ⟨_, n, _, _, _, _, _, q, r, s, t⟩ := h'
  S.ψ.injective (mul_right_cancel₀ (S.spectrum_ncard q) ((relation_respects_ring_ops m h n r t).trans s.symm))
theorem relation_add_mul_preserved (h : respects_quadratic_scaling σ ℛ x x') (h' : respects_quadratic_scaling σ ℛ z z') : respects_quadratic_scaling σ ℛ (x + z) (x' + z') ∧ respects_quadratic_scaling σ ℛ (x * z) (x' * z') := by
  obtain ⟨N, n, f, g, f', g', p, q, r, s, t⟩ := h
  obtain ⟨L, l, f₁, g₁, f₂, g₂, p', q', r', s', t'⟩ := h'
  refine ⟨⟨_, mul_pos n l, f * g₁ + g * f₁, _, f' * g₂ + g' * f₂, _, mul_ne_zero p p', mul_ne_zero q q', ?_, ?_, ?_⟩,
    ⟨_, mul_pos n l, f * f₁, _, f' * f₂, _, mul_ne_zero p p', mul_ne_zero q q', ?_, ?_, ?_⟩⟩
  all_goals first
    | intro y y' u
      replace u := ((m.tot _ (mul_pos n l)).2.2 y y' u).2
      obtain ⟨c, c0, c1, c2⟩ := t y y' (u _ (dvd_mul_right _ _))
      obtain ⟨d, d0, d1, d2⟩ := t' y y' (u _ (dvd_mul_left _ _))
      refine ⟨c * d, mul_ne_zero c0 d0, ?_, ?_⟩ <;> simp only [map_mul, map_add, c1, c2, d1, d2] <;> ring
    | simp only [map_mul, map_add, ← r, ← s, ← r', ← s']
      ring
theorem hensel_lemma_holds (n : 0 < N) (u : a.symplectic_change_of_basis (Λ N) w f) (u' : a.symplectic_change_of_basis (Λ N) w g) : ∃ l w' f' g', Λ N ∈ a.Op ∧ a.symplectic_change_of_basis (Λ N) w' f' ∧
    a.symplectic_change_of_basis (Λ N) w' g' ∧ structure_morphism_data σ (ℛ N) (f * g ^ l) (g * g ^ l) f' g' := by
  obtain ⟨l, r, θ, B, b, -, p⟩ := m.lin N n
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have q : ∀ f, a.symplectic_change_of_basis (Λ N) w f → ∃ f', a.symplectic_change_of_basis (Λ N) ((l + 1) * w) f' ∧ ∀ y y' (c : ℂ), (B *ᵥ fun i => a.ev y' (θ i)) =
      c • (fun i => σ (a.ev y (θ i))) → a.ev y' f' = c ^ w * σ (a.ev y (f * g ^ l)) := fun f u => by
    obtain ⟨P, p1, p2⟩ := (b.full w (f * g ^ l)).1 (by convert bounded_fn_mul u (power_of_bounded_function_q_submodule_and_formal_series u' l) using 1; ring)
    refine ⟨_, approx_homogeneous_eval (θ := fun i => ∑ t, B i t • θ t) (fun i γ h => by
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, approx_component b _ γ h]) (p1.map σ.toRingHom), fun y y' c h => ?_⟩
    rw [p2, comp_aeval_apply, comp_aeval_apply, show σ (aeval _ P) = aeval _ (map σ.toRingHom P) from map_eval σ.toRingHom _ P,
      mul_comm, ← aeval_scaled_homogeneous_subring_filter_adjoin (p1.map _)]
    exact congrArg (aeval · _) (_root_.funext fun i => by simpa [mulVec, dotProduct, mul_comm c] using congrFun h i)
  obtain ⟨f', a1, a2⟩ := q f u
  obtain ⟨g', bound_iterated, k_leq_R_bound⟩ := q g u'
  exact ⟨l, _, f', g', b.op.1, a1, bound_iterated, fun y y' h => (p y y' h).elim fun c h =>
    ⟨_, pow_ne_zero w h.1, a2 y y' c h.2, k_leq_R_bound y y' c h.2⟩⟩
theorem relation_total (x : S.F) : ∃ x', respects_quadratic_scaling σ ℛ x x' := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨N, n, l⟩ := m.cof A u.1.1
  obtain ⟨l, w', f', g', o, a1, a2, t⟩ := hensel_lemma_holds m n (approx_restrict u.2.1 l) (approx_restrict u.1.2.1 l)
  have g_at_base := mul_ne_zero u.1.2.2 (pow_ne_zero l u.1.2.2)
  have g1 : g' ≠ 0 := fun z => g_at_base (eval_constant_coeff fun y => ((m.tot N n).1 y).elim fun y' r => (t y y' r).elim fun c h => by
    simpa [z, h.1, -map_mul] using h.2.2)
  refine ((S.mem (S.ι f' / S.ι g')).2 ⟨_, w', f', g', ⟨⟨o, a2, g1⟩, a1, fun y' h => ?_⟩, div_mul_cancel₀ _ (S.spectrum_ncard g1)⟩).imp
    fun x' h => ⟨N, n, _, _, f', g', g_at_base, g1, by rw [map_mul, map_mul, ← e, mul_assoc], by rw [h, div_mul_cancel₀ _ (S.spectrum_ncard g1)], t⟩
  obtain ⟨y, r⟩ := (m.tot N n).2.1 y'
  obtain ⟨c, c0, c1, c2⟩ := t y y' r
  rw [c1, c2, mul_div_mul_left _ _ c0, ← map_div₀]
  exact ring_equiv_preserves_set σ ((u.mul (bounded_ratio_refl ⟨u.1.1, power_of_bounded_function_q_submodule_and_formal_series u.1.2.1 l, pow_ne_zero l u.1.2.2⟩)).2.2 y (((m.tot N n).2.2 y y' r).1.2 h))
theorem exists_ring_endomorphism_satisfying_relation : ∃ π : S.F →+* S.F, ∀ x, respects_quadratic_scaling σ ℛ x (π x) := by
  choose π p using relation_total (S := S) m
  exact ⟨.mk' ⟨⟨π, relation_functional m (p 1) ⟨1, one_pos, 1, 1, 1, 1, one_ne_zero, one_ne_zero, by simp, by simp,
    fun _ _ _ => ⟨1, by simp⟩⟩⟩, fun x z => relation_functional m (p _) (relation_add_mul_preserved m (p x) (p z)).2⟩
    fun x z => relation_functional m (p _) (relation_add_mul_preserved m (p x) (p z)).1, p⟩
variable {χ : Finset (κ →₀ ℕ)} (b : good_point_struct θ v Γ e χ) (p : ∀ x, respects_quadratic_scaling σ ℛ x (π x)) (fx : ∀ i, π (v i) * S.twisted_discriminant π ^ k = v i)
include b p fx
omit m p in
theorem pi_fixes_component (i : κ) : iterated_power_tower_bounded_height_finiteness π (b.re i).monomial_two_var.1 = (b.re i).monomial_two_var.1 := (polynomial_ring_hom_monomial_formula _ _ _ 1).trans (congrArg _ (by rw [pow_one, fx]))
theorem lift_matrix_invariance : ∀ P ∈ S.R, iterated_power_tower_bounded_height_finiteness π P ∈ S.R := fun P u => by
  let ψ : S.T.R →+* Polynomial S.F := (iterated_power_tower_bounded_height_finiteness π).comp S.R.val.toRingHom
  exact integral_implies_mem_R ((b.product_height.all_elements_integral ⟨P, u⟩).map_of_comp_eq ((ψ.comp (b.product_height.A ⊤ ⊤).subtype).codRestrict S.R fun y => b.product_height.infl_bound_via_A
    (S := S.R.toSubring.comap ψ) (fun c _ => (congrArg (· ∈ S.R) ((pi_maps_constant_polynomial c).trans (congrArg _
      (relation_functional m (p _) (algebra_map_scaled_proportional c))))).mpr (S.R.algebraMap_mem _)) (fun i => (congrArg (· ∈ S.R) (pi_fixes_component b fx i)).mpr (b.re i).monomial_two_var.2)
      y.2) ψ rfl)
theorem map_submodule_by_linear {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = iterated_power_tower_bounded_height_finiteness π P.1) (n : 0 < N) (l : Λ N ≤ Γ) {y y' : S.X} (r : ℛ N y.2 y'.2) {c : ℂ}
    (q : ∀ i, a.ev y'.2 (θ i) = c * σ (a.ev y.2 (θ i))) (s : c * y'.1.1 = σ y.1.1) (f : S.R) (u : ∀ γ ∈ Λ N, S.galois_group_representation γ f = f) :
    ev y' (Φ f) = σ (ev y f) := by
  rw [fin3_sum_eq_n f, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨I, z, -⟩ := b.wz y.2
  have z0 : θ (I 0) ≠ 0 := fun t => z (by rw [t, map_zero])
  have r1 := (mul_one k ▸ b.re (I 0) :).pow j
  obtain ⟨l, -, f', g', -, -, -, t⟩ := hensel_lemma_holds m n (coeff_in_subgroup_image u j) (power_of_bounded_function_q_submodule_and_formal_series (mul_one k ▸ approx_restrict (b.theta_specialization (I 0)) l :) j)
  have e1 := relation_respects_ring_ops m (p (f.1.coeff j / v (I 0) ^ j)) n (by
    rw [map_mul, map_mul, ← mul_assoc, (coeff_r_is_kth_power f j).bounded_div_instance r1 (pow_ne_zero _ z0)]) t
  have e2 := (h (coeff_r_is_kth_power f j).monomial_two_var).trans (polynomial_ring_hom_monomial_formula _ _ _ j)
  have r2 := coeff_r_is_kth_power (Φ (coeff_r_is_kth_power f j).monomial_two_var) j
  rw [e2, Polynomial.coeff_monomial_same] at r2
  obtain ⟨d, d0, d1, d2⟩ := t _ _ r
  have g_inverse_lipschitz := congrArg (a.ev y'.2) (S.inj (show S.ι ((S.r (Φ (coeff_r_is_kth_power f j).monomial_two_var)).coeff j * g') = S.ι (f' * θ (I 0) ^ j) by
    have eventually_property_c_at_top : π (f.1.coeff j) * (S.twisted_discriminant π ^ k) ^ j = π (f.1.coeff j / v (I 0) ^ j) * v (I 0) ^ j := by
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero π).2 (mt r1.z.2 (pow_ne_zero _ z0))), map_pow, mul_assoc,
        ← mul_pow, mul_comm (S.twisted_discriminant π ^ k), fx]
    rw [map_mul, map_mul, ← e1, r1, r2, eventually_property_c_at_top, map_mul]
    ring))
  rw [eval_monomial_formula_kth_power_subalgebra_galois_action r2 e2, eval_monomial_formula_kth_power_subalgebra_galois_action (coeff_r_is_kth_power f j) rfl, map_mul, map_pow, ← s]
  refine mul_right_cancel₀ (d2.trans_ne (mul_ne_zero d0 (by simp [z]))) ?_
  rw [mul_right_comm, ← map_mul, g_inverse_lipschitz]
  simp only [map_mul, map_pow, d1, d2, q]
  ring
end extended_structure_polynomial_ring_hom_triangulation

theorem existence_bounded_morphism : main_existence_statement_galois_analytic_division_framework := fun a k c => by
  classical
  obtain ⟨S⟩ := nonempty_extended_structure c
  refine ⟨S.T, rfl, ⟨⟨.refl _, .refl _, fun _ _ _ => rfl, fun γ y => ⟨S.pair_well_formed γ y, Prod.ext (mul_div_cancel _ _).symm rfl, rfl⟩,
    fun _ => Iff.rfl, ⟨fun γ => S.epsilon_lift_satisfies_predicate (fun _ => rfl) fun c => ⟨c, rfl, extended_structure_polynomial_ring_hom_triangulation.pi_fixes_algebra_map γ c⟩, rfl⟩,
    fun b => ⟨(S.r b).eval 1, fun y => (Polynomial.eval₂_at_one (a.ev y).toRingHom).symm⟩, fun A o i f m => ?_,
    fun Γ w κ _ θ 𝒯 e b hk => ?_⟩⟩⟩
  · obtain ⟨l, c, x, h, q, rfl⟩ := S.weight_element_decomposition_galois_invariant o m
    exact ⟨l, c, fun t => (q t).1.monomial_two_var, fun t => ⟨extended_structure_polynomial_ring_hom_triangulation.digit_weighted_with_piecewise_gamma.2 ⟨_, _, (q t).1, rfl⟩, fun γ g => Subtype.ext ((S.group_action_monomial_coefficient γ rfl).trans
      (congrArg _ ((q t).2 γ g)))⟩, fun y => (map_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => (map_smul _ _ _).trans
        (congrArg _ ((extended_structure_polynomial_ring_hom_triangulation.eval_monomial_formula_kth_power_subalgebra_galois_action (q t).1 rfl (1, y)).trans ((congrArg _ (one_pow i)).trans (mul_one _))).symm))⟩
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, E, fx⟩ := S.base_three_property_automorphism_valuation_transfer b.tocartan_matrix_condition
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := extended_structure_polynomial_ring_hom_triangulation.identity_map_ofReal b u hk hχ
  refine ⟨m.product_height, .refl _, fun _ => Iff.rfl, fun y i => (extended_structure_polynomial_ring_hom_triangulation.eval_monomial_formula_kth_power_subalgebra_galois_action (m.re i) rfl (1, y)).trans ((congrArg _ (one_pow 1)).trans
    ((mul_one _).trans (map_prod _ _ _))), fun A _ => A.card_le_univ.trans (Nat.le_succ _), hχ, E, fun σ Λ ℛ s r l p => ?_⟩
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.structure_special_element_closure_congruence σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ π : S.F →+* S.F, (∀ x, extended_structure_polynomial_ring_hom_triangulation.respects_quadratic_scaling σ ℛ x (π x)) ∧
        ∀ I : Fin (e + 1) → κ, π (∏ l, v (I l)) * S.twisted_discriminant π ^ k = ∏ l, v (I l) := fun σ ℛ s r p =>
    (extended_structure_polynomial_ring_hom_triangulation.exists_ring_endomorphism_satisfying_relation r).imp fun π q => ⟨q, fun I => Eq.trans (by
      rw [congrArg (S.twisted_discriminant π ^ ·) hk]; simp [Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun t _ => fx π
      (fun c h => (extended_structure_polynomial_ring_hom_triangulation.relation_functional r (q _) (extended_structure_polynomial_ring_hom_triangulation.algebra_map_scaled_proportional c)).trans (congrArg _ (Subtype.ext (s c h)))) (fun i j x n h => extended_structure_polynomial_ring_hom_triangulation.relation_functional r (q x)
        ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z =>
          ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩) (I t))⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (extended_structure_polynomial_ring_hom_triangulation.with_flipped_relation r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], funext fun i => extended_structure_polynomial_ring_hom_triangulation.ring_equiv_symm_solve z.1 (congrFun z.2 i)⟩
  refine ⟨extended_structure_polynomial_ring_hom_triangulation.gamma_in_level3_implies_L_property (fun x => extended_structure_polynomial_ring_hom_triangulation.relation_functional r (q _) (q' x).symm) (fun x => extended_structure_polynomial_ring_hom_triangulation.relation_functional (extended_structure_polynomial_ring_hom_triangulation.with_flipped_relation r) (q' _) (q x).symm)
    (extended_structure_polynomial_ring_hom_triangulation.lift_matrix_invariance r m q f) (extended_structure_polynomial_ring_hom_triangulation.lift_matrix_invariance (extended_structure_polynomial_ring_hom_triangulation.with_flipped_relation r) m q' f'), S.epsilon_lift_satisfies_predicate (fun _ => rfl) fun c => ⟨_, rfl, extended_structure_polynomial_ring_hom_triangulation.relation_functional r (q _) (extended_structure_polynomial_ring_hom_triangulation.algebra_map_scaled_proportional c)⟩,
    fun i => Subtype.ext (extended_structure_polynomial_ring_hom_triangulation.pi_fixes_component m f i), fun N A n h y y' t t' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p y y' (((r.tot N n).2.2 y y' z).2 1 (one_dvd N))
  have c1 := mul_ne_zero (pow_ne_zero (e + 1) c0) t'.ne_zero
  refine ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 t.ne_zero) c1), fun g z' => extended_structure_polynomial_ring_hom_triangulation.map_submodule_by_linear r m q f (fun _ => rfl) n (l N)
    (y := (t, y)) (c := c ^ (e + 1)) z (fun I => ?_) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g
    fun γ o => z' γ (h γ o)⟩
  show a.ev y' _ = _ * σ (a.ev y _)
  simp [fun i => show a.ev y' (θ i) = c * σ (a.ev y (θ i)) from congrFun d i, Finset.prod_mul_distrib]

end almost_complex_lattice_automorphic.galois_analytic_division_framework.W
