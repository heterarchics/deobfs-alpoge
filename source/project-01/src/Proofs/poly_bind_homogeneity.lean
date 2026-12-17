import Proofs.poly_eval_projection
set_option autoImplicit false

namespace transcendence_bounded_freeness.embedding_data_multivariate_system_framework
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425
noncomputable section
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth}
section
variable {τ k L : Type} [Field k] {a b : τ → MvPolynomial τ k}
theorem eval_bind_inverse [CommRing L] [Algebra k L] (h : ∀ j, bind₁ b (a j) = X j) (x : τ → L) : term_app a (term_app b x) = x :=
  funext fun j => (aeval_bind_composition b x (a j)).trans (by rw [h, aeval_X])
theorem bind_bind_inverse (h : ∀ j, bind₁ b (a j) = X j) (G : MvPolynomial τ k) : bind₁ b (bind₁ a G) = G :=
  (aeval_bind_composition a b G).symm.trans (by rw [show term_app a b = X from funext h, aeval_X_left_apply])
theorem bind_preserves_homogeneity_birational_change (h : ∀ j, (b j).IsHomogeneous 1) {G : MvPolynomial τ k} {e : ℕ} (g : G.IsHomogeneous e) :
    (bind₁ b G).IsHomogeneous e := by
  have := g.aeval b h
  rwa [one_mul] at this
theorem homogeneous_component_commutes_bind (h : ∀ j, (b j).IsHomogeneous 1) (G : MvPolynomial τ k) (m : ℕ) :
    homogeneousComponent m (bind₁ b G) = bind₁ b (homogeneousComponent m G) := by
  conv_lhs => rw [← sum_homogeneousComponent G, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun n _ => homogeneousComponent_of_mem (bind_preserves_homogeneity_birational_change h (homogeneousComponent_isHomogeneous n G)), Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using e), map_zero]
theorem eval_bind_smul [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) (c : L) (x : τ → L) : term_app b (c • x) = c • term_app b x := by
  rw [vec_mat_smul_left h, pow_one]
theorem vec_mat_zero [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) : term_app b (0 : τ → L) = 0 := by
  simpa using eval_bind_smul h (0 : L) 0
theorem aeval_homogeneous_in_span [CommRing L] [Algebra k L] {G : MvPolynomial τ k} (g : G.IsHomogeneous 1) (x : τ → L) :
    aeval x G ∈ Submodule.span k (Set.range x) :=
  (Submodule.span_le (p := (Submodule.span k (Set.range x)).comap (aeval x : _ →ₐ[k] L).toLinearMap)).2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨j, (aeval_X x j).symm⟩) (homogeneousSubmodule_one_eq_span_X.le g)
theorem valuation_span_bound_instance [Fintype τ] [Field L] [Algebra k L] {O : ValuationSubring L} (o : Over k O) {x : τ → L} {u : L}
    (h : u ∈ Submodule.span k (Set.range x)) : O.valuation u ≤ value_group_of_family O x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O x j
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
end

structure birational_change_data (D : enriched_data σ) where
  (a b F : Fin (D.M + 1) → tangent_space_structure D.M σ.Q)
  ha : ∀ j, (a j).IsHomogeneous 1
  hb : ∀ j, (b j).IsHomogeneous 1
  a_anticommutes_with_b : ∀ j, bind₁ b (a j) = X j
  b_prime_anticommutes_with_a : ∀ j, bind₁ a (b j) = X j
  addition_is_invariant : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, poly_roots_set (x j)) → ∀ j, poly_roots_set (term_app a x j)
  bool_flag_fin4 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, poly_roots_set (x j)) → ∀ j, poly_roots_set (term_app b x j)
  I : Ideal (tangent_space_structure D.M σ.Q)
  hI : ∀ G, G ∈ I ↔ bind₁ b G ∈ D.I
  hF : ∀ j, (F j).IsHomogeneous D.δ
  c : σ.Q
  c0 : c ≠ 0
  rel : ∀ j, bind₁ b (F j) - C c * bind₁ D.F (b j) ∈ D.I

namespace birational_change_data
variable {D : enriched_data σ} (h : birational_change_data D)
section
variable {L : Type} [CommRing L] [Algebra σ.Q L] {x : Fin (D.M + 1) → L}
theorem aeval_a_pullback (hx : ∀ G ∈ h.I, aeval x G = 0) : ∀ G ∈ D.I, aeval (term_app h.a x) G = 0 := fun G g =>
  (aeval_bind_composition _ _ G).trans (hx _ ((h.hI _).2 (by rwa [bind_bind_inverse h.a_anticommutes_with_b])))
theorem aeval_b_pullback (hx : ∀ G ∈ D.I, aeval x G = 0) : ∀ G ∈ h.I, aeval (term_app h.b x) G = 0 := fun G g =>
  (aeval_bind_composition _ _ G).trans (hx _ ((h.hI _).1 g))
theorem F_b_relation (hx : ∀ G ∈ D.I, aeval x G = 0) : term_app h.F (term_app h.b x) = algebraMap σ.Q L h.c • term_app h.b (term_app D.F x) := funext fun j => by
  have := hx _ (h.rel j)
  rw [map_sub, map_mul, aeval_C, ← aeval_bind_composition, ← aeval_bind_composition, sub_eq_zero] at this
  exact this
theorem F_a_relation (hx : ∀ G ∈ h.I, aeval x G = 0) : term_app h.a (term_app h.F x) = algebraMap σ.Q L h.c • term_app D.F (term_app h.a x) := by
  have := h.F_b_relation (h.aeval_a_pullback hx)
  rw [eval_bind_inverse h.b_prime_anticommutes_with_a] at this
  rw [this, eval_bind_smul h.ha, eval_bind_inverse h.a_anticommutes_with_b]
end
theorem hom : Hom h.I := fun G g m => (h.hI _).2 (homogeneous_component_commutes_bind h.hb G m ▸ D.hom _ ((h.hI _).1 g) m)
theorem F_maps_I_to_I : ∀ G ∈ h.I, bind₁ h.F G ∈ h.I := fun G g => by
  have e : ∀ G, aeval (Ideal.Quotient.mkₐ σ.Q D.I ∘ X) G = 0 ↔ G ∈ D.I := fun G => by
    rw [← aeval_unique]; exact Ideal.Quotient.eq_zero_iff_mem
  rw [h.hI, ← e, ← aeval_bind_composition, ← aeval_bind_composition, h.F_b_relation fun G => (e G).2]
  exact ideal_containment_preserved_under_scaling h.hom (h.aeval_b_pullback fun G g => (aeval_bind_composition _ _ G).trans ((e _).2 (D.maps G g))) _ G g
def pre : exterior_clifford_module_structure σ where
  M := D.M
  δ := D.δ
  two := D.two
  f i j := succ_from_bound (h.F j) i
  is_homogeneous_7 i j := homogeneous_preserved_by_projection (h.hF j) i
  F := h.F
  lim _ := coeff_rep_commutes _
  I := h.I
  prime := by
    have := D.prime
    exact (Ideal.ext h.hI : h.I = D.I.comap (bind₁ h.b)) ▸ Ideal.IsPrime.comap _
  hom := h.hom
  maps := h.F_maps_I_to_I
  nd x hx z := by
    have e := h.F_a_relation hx
    rw [show term_app h.F x = 0 from z, vec_mat_zero h.ha] at e
    rw [← eval_bind_inverse h.b_prime_anticommutes_with_a x, D.nd _ (h.aeval_a_pullback hx) ((smul_eq_zero.1 e.symm).resolve_left h.c0), vec_mat_zero h.hb]
theorem a_maps_pre_P_to_D_P {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ h.pre.P) : term_app h.a x ∈ D.P :=
  membership_in_diophantine_set_via_map D.toexterior_clifford_module_structure h.pre h.a h.ha (fun _ v => ⟨h.c, h.c0, h.F_a_relation v⟩) hx
    (fun z => hx.1 (by rw [← eval_bind_inverse h.b_prime_anticommutes_with_a x, show term_app h.a x = 0 from z]; exact vec_mat_zero h.hb)) (h.aeval_a_pullback hx.2.1) (h.addition_is_invariant x hx.2.2.1)
theorem b_maps_D_P_to_pre_P {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) : term_app h.b x ∈ h.pre.P :=
  membership_in_diophantine_set_via_map h.pre D.toexterior_clifford_module_structure h.b h.hb (fun _ v => ⟨h.c⁻¹, inv_ne_zero h.c0, (eq_inv_smul_iff₀ h.c0).2 (h.F_b_relation v).symm⟩) hx
    (fun z => hx.1 (by rw [← eval_bind_inverse h.a_anticommutes_with_b x, show term_app h.b x = 0 from z]; exact vec_mat_zero h.ha)) (h.aeval_b_pullback hx.2.1) (h.bool_flag_fin4 x hx.2.2.1)
theorem mem_2 {x : Fin (D.M + 1) → σ.Q} (hx : term_app h.a x ∈ D.P) : x ∈ h.pre.P := eval_bind_inverse h.b_prime_anticommutes_with_a x ▸ h.b_maps_D_P_to_pre_P hx
def lifted_data : enriched_data σ where
  toexterior_clifford_module_structure := h.pre
  κ := D.κ
  pos := D.pos
  dim := by
    have s : Function.Surjective ((Ideal.Quotient.mkₐ σ.Q D.I).comp (bind₁ h.b)) :=
      (Ideal.Quotient.mkₐ_surjective σ.Q D.I).comp fun G => ⟨_, bind_bind_inverse h.a_anticommutes_with_b G⟩
    exact ((Ideal.quotientEquivAlgOfEq σ.Q (Ideal.ext fun G => (h.hI G).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective s)).trdeg_eq.trans D.dim
  stab_u x hx := by
    obtain ⟨e, he⟩ := D.stab_u _ (h.a_maps_pre_P_to_D_P hx)
    refine ⟨e * h.c⁻¹, h.mem_2 ?_⟩
    have := (eval_bind_smul h.ha (e * h.c⁻¹) (term_app h.F x)).trans (congrArg _ (h.F_a_relation hx.2.1))
    rw [smul_smul, show e * h.c⁻¹ * algebraMap σ.Q σ.Q h.c = e from inv_mul_cancel_right₀ h.c0 e] at this
    exact this ▸ he
  dense G e g n :=
    let ⟨x, hx, z⟩ := D.dense _ e (bind_preserves_homogeneity_birational_change h.hb g) fun m => n ((h.hI G).2 m)
    ⟨_, h.b_maps_D_P_to_pre_P hx, fun y => z ((aeval_bind_composition h.b x G).symm.trans y)⟩
theorem transfer_ideal_transfer (c : D.integral_span_condition) : h.lifted_data.integral_span_condition := by
  refine ⟨fun G g l => ?_, fun L _ _ x e u hu ratio_le_sum_cross => ?_⟩
  · exact (bind_bind_inverse h.b_prime_anticommutes_with_a G).symm.trans (by rw [c.1 _ ((h.hI G).1 g) (bind_preserves_homogeneity_birational_change h.hb l), map_zero]; rfl)
  have s : ∀ j, x j ∈ Submodule.span σ.Q (Set.range (term_app h.a x)) := fun j =>
    congrFun (eval_bind_inverse h.b_prime_anticommutes_with_a x) j ▸ aeval_homogeneous_in_span (h.hb j) (term_app h.a x)
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => aeval_homogeneous_in_span (h.ha j) x) (c.2 L (term_app h.a x) (le_antisymm (fun G g => ?_)
    (h.aeval_a_pullback e.ge)) u (adjoin_le_iff.2 (Set.range_subset_iff.2 fun j => ?_) hu) fun O o =>
      (ratio_le_sum_cross O o).trans (Finset.sup_le fun j _ => valuation_span_bound_instance o (s j)))
  · exact bind_bind_inverse h.a_anticommutes_with_b G ▸ (h.hI _).1 (e.le ((aeval_bind_composition h.a x G).symm.trans g))
  · exact (Submodule.span_le (p := Subalgebra.toSubmodule (adjoin σ.Q (Set.range (term_app h.a x))).toSubalgebra)).2 (subset_adjoin _ _) (s j)
end birational_change_data

theorem linear_map_preserves_reduction (D : enriched_data σ) (a b : Fin (D.M + 1) → tangent_space_structure D.M σ.Q) (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (a_anticommutes_with_b : ∀ j, bind₁ b (a j) = X j) (b_prime_anticommutes_with_a : ∀ j, bind₁ a (b j) = X j)
    (addition_is_invariant : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, poly_roots_set (x j)) → ∀ j, poly_roots_set (term_app a x j))
    (bool_flag_fin4 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, poly_roots_set (x j)) → ∀ j, poly_roots_set (term_app b x j)) : ∃ h : birational_change_data D, h.a = a ∧ h.b = b :=
  ⟨⟨a, b, fun j => bind₁ a (bind₁ D.F (b j)), ha, hb, a_anticommutes_with_b, b_prime_anticommutes_with_a, addition_is_invariant, bool_flag_fin4, D.I.comap (bind₁ b), fun _ => Iff.rfl, fun j => bind_preserves_homogeneity_birational_change ha (by
    have := (hb j).aeval D.F (map_field_element D.toexterior_clifford_module_structure)
    rwa [mul_one] at this), 1, one_ne_zero, fun j => by rw [bind_bind_inverse a_anticommutes_with_b, map_one, one_mul, sub_self]; exact zero_mem _⟩, rfl, rfl⟩

end
end transcendence_bounded_freeness.embedding_data_multivariate_system_framework
