module
public import Proofs.derivation_height_nonvanishing
public import Proofs.specialization_transcendence
public import Proofs.algebra_map_independence
public import Proofs.nonvanishing_poly_eval
public import Proofs.galois_valuation_approximation_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem galois_invariance_of {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {v : σ → A}
    (h : bounded_algebraic_dependence e v) : bounded_algebraic_dependence e fun i => f (v i) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, hb, (tensor_product_transcendence_degree.aeval_alg_hom_commute f.toIntAlgHom v H).trans (by rw [hz, map_zero])⟩

private theorem approx_bound_unit_implies {τ F : Type} [CommRing F] {m : ℕ} {y : τ → F} {x : F}
    (h : bounded_algebraic_dependence m fun _ : Unit => x) : bounded_dependence_with_constant m y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option τ)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H,
    fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem aeval_commutes_with_algebra_map_bounded_dependence_approximation {σ A B : Type} [CommRing A] [CommRing B] [Algebra A B] (v : σ → A)
    (p : MvPolynomial σ ℤ) : aeval (fun i => algebraMap A B (v i)) p = algebraMap A B (aeval v p) :=
  tensor_product_transcendence_degree.aeval_alg_hom_commute (algebraMap A B).toIntAlgHom v p

private theorem iterated_aeval_compose {n κ E A : Type} [CommRing E] [CommRing A] [Algebra E A] (c : κ → E)
    (y : n ⊕ Unit → A) (F : MvPolynomial (n ⊕ κ) ℤ) :
    aeval y (aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i) : n ⊕ κ → MvPolynomial (n ⊕ Unit) E) F) =
      aeval (Sum.elim (fun l => y (Sum.inl l)) fun i => algebraMap E A (c i)) F := by
  refine (tensor_product_transcendence_degree.aeval_alg_hom_commute (aeval y : MvPolynomial (n ⊕ Unit) E →ₐ[E] A).toRingHom.toIntAlgHom
    _ F).symm.trans ?_
  refine congrArg (fun f => (aeval f : MvPolynomial (n ⊕ κ) ℤ →ₐ[ℤ] A) F) ?_
  funext j
  rcases j with l | i <;> simp

theorem main_approximation_existence_bounded_dependence_approximation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (all_evals_vanish : affine_linear_polynomial G) (S : number_field_setup) {g m : ℕ}
    (hgm : g ≤ m) (hr : S.r + 1 ≤ m) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.pointed_stalk_hom K₀} {orthogonal_pair_l : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (morphism_evaluation_at_points : S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀) {κ : Type} (c : κ → S.E)
    (hc : ∀ i, bounded_algebraic_dependence m fun _ : Unit => c i)
    (F : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hF : bounded_height_number_field_structure m F)
    (hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) F ≠ 0) :
    ∃ (q : S.G.pointed_stalk_hom S.E) (x : Fin (S.r + 1) → S.E), S.ω.base_point_condition orthogonal_pair_l x ∧ q.compatibility_condition_extension_data_boundedness x ∧
      (∀ l, bounded_algebraic_dependence (G^[6] m) fun _ : Unit => x l) ∧ aeval (Sum.elim x c) F ≠ 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  have measurable_g : ∀ b, b ≤ G b := galois_valuation_approximation_2.g_dominates_identity_bounded_complexity_framework hG
  set v₀ : Fin (S.r + 1) ⊕ κ → K₀ := Sum.elim ζ fun i => algebraMap S.E K₀ (c i) with hv₀
  set inv₀ : K₀ := (aeval v₀ F)⁻¹ with h_inv_def
  let v : Fin (S.r + 1) ⊕ Unit → K₀ := Sum.elim ζ fun _ => inv₀
  let t : T₀ → AlgebraicClosure K₀ := fun s => algebraMap K₀ (AlgebraicClosure K₀) (ζ s)
  let w : Fin (S.r + 1) ⊕ Unit → AlgebraicClosure K₀ := fun j => algebraMap K₀ (AlgebraicClosure K₀) (v j)
  obtain ⟨hind, h_forall_i_5, hsize⟩ :=
    step_unconditional_bound_b.algebraic_independence_preservation_bounded_dependence_auxiliary S (Ω := AlgebraicClosure K₀) morphism_evaluation_at_points.2.2.1 morphism_evaluation_at_points.2.2.2
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk (AlgebraicClosure K₀) (Empty ⊕ T₀)
    (step_unconditional_bound_b.algebra_map_sum_elim S (Ω := AlgebraicClosure K₀) ζ T₀) hind
  have hinv : bounded_dependence_with_constant (G m) (step_unconditional_bound_b.algebra_map_sum_elim S (Ω := AlgebraicClosure K₀) ζ T₀)
      (algebraMap K₀ (AlgebraicClosure K₀) inv₀) := by
    refine (hT.1.2.1 E m (Fin (S.r + 1) ⊕ κ)).1 (fun j => algebraMap K₀ (AlgebraicClosure K₀) (v₀ j)) _
      (fun j => ?_) ⟨1, F, one_is_approximable_at_every_degree m, hF, ?_, ?_⟩
    · rcases j with l | i
      · exact (hsize l).mono hgm
      · change bounded_dependence_with_constant m _ (algebraMap K₀ (AlgebraicClosure K₀) (algebraMap S.E K₀ (c i)))
        rw [← IsScalarTower.algebraMap_apply]
        exact approx_bound_unit_implies (galois_invariance_of (algebraMap S.E (AlgebraicClosure K₀)) (hc i))
    · rw [aeval_commutes_with_algebra_map_bounded_dependence_approximation]
      exact (map_ne_zero _).2 hF0
    · rw [aeval_commutes_with_algebra_map_bounded_dependence_approximation, map_one, ← map_mul, h_inv_def, mul_inv_cancel₀ hF0, map_one]
  have hw : ∀ j, bounded_dependence_with_constant (G m) (step_unconditional_bound_b.algebra_map_sum_elim S (Ω := AlgebraicClosure K₀) ζ T₀) (w j) := by
    rintro (l | ⟨⟩)
    · exact (hsize l).mono (hgm.trans (measurable_g m))
    · exact hinv
  have hcard : Fintype.card Empty + Fintype.card T₀ + Fintype.card (Fin (S.r + 1) ⊕ Unit) ≤ G m := by
    have h1 : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
    have h2 : 2 * m + 2 ≤ G m := le_trans (by nlinarith)
      ((Nat.pow_le_pow_right (by omega : 0 < m + 2) (by omega : 2 ≤ m + 2)).trans (hG.2 m))
    simp only [Fintype.card_empty, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨a, ha0, h_total_degree_le_s, ha⟩ := all_evals_vanish (G m) (AlgebraicClosure K₀) S.E Empty T₀ (Fin (S.r + 1) ⊕ Unit)
    (fun i => i.elim) t w hcard hind h_forall_i_5 hw
  obtain ⟨cg, hcg, h_nonvanishing_10⟩ := number_field_setup.exists_nonvanishing_integer_eval ha0 h_total_degree_le_s
  obtain ⟨w', submodule_span, homogeneous_submodule_as_span⟩ := ha (G (G m)) cg (hG.1 (measurable_g m)) hcg h_nonvanishing_10
  have hspec : ∀ q : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E, aeval v q = 0 → aeval w' q = 0 := fun q hq => by
    have h := homogeneous_submodule_as_span (rename Sum.inr q) (by
      rw [aeval_rename]
      exact (tensor_product_transcendence_degree.aeval_alg_hom_commute (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) v q).trans
        (by rw [hq, map_zero]))
    rw [aeval_rename] at h
    exact h
  obtain ⟨hΛ, h_eval_at_points, hρ⟩ := morphism_evaluation_at_points.1
  have hxo : w' (Sum.inl orthogonal_pair_l) = 1 := by
    have h := hspec (X (Sum.inl orthogonal_pair_l) - 1) (by simp [v, h_eval_at_points])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have h_fun_eq : ∀ i, aeval (fun l => w' (Sum.inl l)) (S.ρ i) = 0 := fun i => by
    have h := hspec (rename Sum.inl (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename, aeval_map_algebraMap]
      exact hρ i)
    rw [aeval_rename, aeval_map_algebraMap] at h
    exact h
  obtain ⟨q, hq⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous h_fun_eq
    ⟨orthogonal_pair_l, hΛ, show w' (Sum.inl orthogonal_pair_l) ≠ 0 by rw [hxo]; exact one_ne_zero⟩
  refine ⟨q, fun l => w' (Sum.inl l), ⟨hΛ, hxo, h_fun_eq⟩, hq, fun l => ?_, ?_⟩
  · have h3 : G^[3] m ≤ G^[6] m := Function.monotone_iterate_of_id_le measurable_g (by norm_num) m
    exact (step_unconditional_bound_b.empty_index_transitivity (submodule_span (Sum.inl l))).mono h3
  ·
    let P : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E :=
      aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i)) F
    have h := hspec (P * X (Sum.inr ()) - 1) (by
      rw [map_sub, map_mul, aeval_X, map_one, iterated_aeval_compose]
      exact sub_eq_zero.2 (mul_inv_cancel₀ hF0))
    rw [map_sub, map_mul, aeval_X, map_one, iterated_aeval_compose, sub_eq_zero] at h
    intro h0
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [show (Sum.elim (fun l => w' (Sum.inl l)) fun i => c i) = Sum.elim (fun l => w' (Sum.inl l)) c from rfl,
      h0, zero_mul] at h
    exact zero_ne_one h

end valuation_height_bounds_4.derivation_height_main.bounded_dependence_approximation
