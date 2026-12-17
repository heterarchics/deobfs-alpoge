import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace effective_complexity_bounds.K
namespace algebraic_dependence_decomposition

theorem common_alg_closure_extension (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω), Nonempty (L →ₐ[k] Ω) ∧ Nonempty (L' →ₐ[k] Ω) := by
  have : Nontrivial (TensorProduct k L L') :=
    (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := L) (B := L') (algebraMap k L').injective).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k L L')
  let _ : Field (TensorProduct k L L' ⧸ m) := Ideal.Quotient.field m
  let π := (IsScalarTower.toAlgHom k _ (AlgebraicClosure (TensorProduct k L L' ⧸ m))).comp (Ideal.Quotient.mkₐ k m)
  exact ⟨AlgebraicClosure (TensorProduct k L L' ⧸ m), inferInstance, inferInstance, inferInstance,
    ⟨π.comp Algebra.TensorProduct.includeLeft⟩, ⟨π.comp Algebra.TensorProduct.includeRight⟩⟩

theorem sigma_tendsto_at_top (L L' : Type) [Field L] [Field L'] [Algebra dual_algebraic_closure_Q L] [Algebra dual_algebraic_closure_Q L'] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω)
    (_ : IsAlgClosed Ω), Uncountable Ω ∧ Nonempty (L →ₐ[dual_algebraic_closure_Q] Ω) ∧ Nonempty (L' →ₐ[dual_algebraic_closure_Q] Ω) := by
  let _ : Algebra dual_algebraic_closure_Q ℂ := (IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  obtain ⟨F, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := common_alg_closure_extension dual_algebraic_closure_Q L L'
  obtain ⟨Ω, _, _, _, ⟨j⟩, ⟨j'⟩⟩ := common_alg_closure_extension dual_algebraic_closure_Q F ℂ
  exact ⟨Ω, inferInstance, inferInstance, inferInstance,
    (j'.toRingHom.injective.comp Complex.ofReal_injective).uncountable, ⟨j.comp f⟩, ⟨j.comp f'⟩⟩

theorem eventually_specialization (a : dual_algebraic_closure_Q) : ∀ᶠ R in Filter.atTop, dimension_parameters R a := by
  obtain ⟨p, o, e⟩ : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ dual_algebraic_closure_Q).2 (Algebra.IsAlgebraic.isAlgebraic a)
  let H : MvPolynomial Unit ℤ := p.toMvPolynomial ()
  filter_upwards [Filter.eventually_ge_atTop H.totalDegree, Filter.eventually_ge_atTop (∑ m ∈ H.support, (H.coeff m).natAbs)] with R a b
  exact ⟨H, fun h => o (Polynomial.toMvPolynomial_injective () (h.trans (map_zero _).symm)), ⟨a, b.trans Nat.lt_two_pow_self.le⟩,
    (aeval_toMvPolynomial _ _ _).trans e⟩

variable {σ κ F Ω : Type} [Field F] [Algebra dual_algebraic_closure_Q F] [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {g : ℕ}
theorem eventually_multivar_poly_property (P : MvPolynomial σ dual_algebraic_closure_Q) : ∀ᶠ R in Filter.atTop, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P := by
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree, eventually_specialization 0,
    (Filter.eventually_all_finset P.support).2 fun m _ => eventually_specialization (P.coeff m)] with R a b c
  refine ⟨a, fun m => ?_⟩
  by_cases h : m ∈ P.support
  · exact c m h
  · rwa [notMem_support_iff.1 h]

def dependent_on_subset (g : ℕ) (a : σ → Ω) (b : Ω) : Prop := ∃ P : MvPolynomial (σ ⊕ Unit) dual_algebraic_closure_Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P ∧
  aeval (Sum.elim a fun _ => b) P = 0 ∧ ∃ t, aeval (Sum.elim a fun _ => t) P ≠ 0

theorem dependent_on_subset.nat_rank_implies_real_rank [IsAlgClosed F] (h : F →ₐ[dual_algebraic_closure_Q] Ω) {z : σ → F} {b : Ω} (r : dependent_on_subset g (h ∘ z) b) : ∃ c, h c = b := by
  obtain ⟨P, -, e, t, n⟩ := r
  let s : MvPolynomial (σ ⊕ Unit) dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] Polynomial F := aeval (Sum.elim (Polynomial.C ∘ z) fun _ => Polynomial.X)
  have k : ∀ t, Polynomial.aevalTower h t (s P) = aeval (Sum.elim (h ∘ z) fun _ => t) P := fun t =>
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower h t).comp s) (by rintro (i | i) <;> simp [s])) P
  let _ := h.toRingHom.toAlgebra
  have i : IsAlgebraic F b := ⟨s P, fun o => n (by rw [← k, o, map_zero]), (k b).trans e⟩
  exact minpoly.mem_range_of_degree_eq_one F b (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible i.isIntegral))

theorem dependent_on_subset.small (binomial_poly_def : ranking_property) (o : 1 ≤ g) {a : Empty → Ω} {b : Ω} (r : dependent_on_subset g a b) : ∃ c, dimension_parameters (U 1 g) c ∧ algebraMap dual_algebraic_closure_Q Ω c = b := by
  obtain rfl : a = Algebra.ofId dual_algebraic_closure_Q Ω ∘ Empty.elim := funext (·.elim)
  obtain ⟨c, rfl⟩ := r.nat_rank_implies_real_rank _
  obtain ⟨P, p, e, t, n⟩ := r
  have i : Function.Injective fun _ : Empty ⊕ Unit => () := by rintro (a | a) (b | b) _ <;> first | rfl | contradiction
  refine ⟨c, (binomial_poly_def dual_algebraic_closure_Q Unit Empty g (by simpa)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => n ?_, p.multi_poly_index_map o i, ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, cost_structure.map (Algebra.ofId dual_algebraic_closure_Q Ω) _ P p, ← e]
    congr 2
    funext l
    rcases l with l | l
    exacts [l.elim, rfl]

theorem sub_2 (binomial_poly_def : ranking_property) [Fintype σ] (o : card σ + 2 ≤ g) {P Q : MvPolynomial σ dual_algebraic_closure_Q} (p : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (q : monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 2 g) (P - Q) := by
  have l := U_lower_bound 1 g
  have a := ((binomial_poly_def dual_algebraic_closure_Q σ (Fin 2) g (by simpa)).2.1 ![C ((-1 : ℤ) : dual_algebraic_closure_Q), Q]
    (Fin.forall_fin_two.2 ⟨constant_polynomial_valuation (by omega) (int_natAbs_lt_implies_valuation (by simp; omega)), q⟩)).2
  have b := ((binomial_poly_def dual_algebraic_closure_Q σ (Fin 2) (U 1 g) (by simp; omega)).2.1 ![P, _] (Fin.forall_fin_two.2 ⟨p.mono l, a⟩)).1
  rw [U_iterate_add] at b
  simpa [sub_eq_add_neg] using b

variable [IsAlgClosed Ω] (S_k : effective_field_structure)
include S_k
theorem up {P : MvPolynomial σ dual_algebraic_closure_Q} (p : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) : fast_growing_bounds_algebraic.monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (map (algebraMap dual_algebraic_closure_Q Ω) P) :=
  ⟨by simpa [totalDegree, support_map_of_injective _ (algebraMap dual_algebraic_closure_Q Ω).injective] using p.1.trans (U_lower_bound 1 g), fun m => by
    rw [coeff_map]; exact (S_k Ω Empty Empty g (by simp) ‹_›).2.2.2.2.1 _ (p.2 m)⟩

theorem val_tendsto_inf {P : MvPolynomial σ Ω} (p : fast_growing_bounds_algebraic.monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) : ∃ Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) Q ∧ map (algebraMap dual_algebraic_closure_Q Ω) Q = P := by
  have i := (algebraMap dual_algebraic_closure_Q Ω).injective
  have l := U_succ_lower_bound 0 g
  choose c n e using fun m => (S_k Ω Empty Empty g (by simp) ‹_›).2.2.2.1 _ (p.2 m)
  obtain ⟨Q, rfl⟩ : ∃ Q, map (algebraMap dual_algebraic_closure_Q Ω) Q = P :=
    ⟨∑ m ∈ P.support, monomial m (c m), by simp only [map_sum, map_monomial, e, support_sum_monomial_coeff]⟩
  refine ⟨Q, ⟨?_, fun m => ?_⟩, rfl⟩
  · simpa [totalDegree, support_map_of_injective _ i] using p.1.trans (U_lower_bound 1 g)
  · rw [← i ((e m).trans (coeff_map _ _ _))]
    exact (n m).mono (by simp at l; omega)

section
variable {T : fast_growing_bounds_algebraic.relation_data_fast_growing_bounds_algebraic Ω} {α : Type} [fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure Ω α] {w w' : T.W} {a a' : α}
omit S_k [IsAlgClosed Ω] in
theorem eval_comp_ring_hom (a : α) (P) : fast_growing_bounds_algebraic.ev a (map (algebraMap dual_algebraic_closure_Q Ω) P) = aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e (K := Ω) a) P := eval_map _ _ _

theorem equiv_relation_transfer (h : fast_growing_bounds_algebraic.Eqv T (U 1 g) w a w' a') (P Q) (p : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (q : monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q) :
    T.r w (aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e a) P) (aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e a) Q) ↔ T.r w' (aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e a') P) (aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e a') Q) := by
  simpa only [eval_comp_ring_hom] using h _ _ (up S_k p) (up S_k q)

theorem criterion (h : ∀ P Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) P → monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) Q → (T.r w (aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e a) P) (aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e a) Q) ↔
    T.r w' (aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e a') P) (aeval (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e a') Q))) : fast_growing_bounds_algebraic.Eqv T g w a w' a' := fun P Q p q => by
  obtain ⟨P', p', rfl⟩ := val_tendsto_inf S_k p
  obtain ⟨Q', q', rfl⟩ := val_tendsto_inf S_k q
  simpa only [eval_comp_ring_hom] using h P' Q' p' q'

theorem equiv_implies_dependence {w w'} (h : fast_growing_bounds_algebraic.Eqv (trivial_spectrum_instance Ω) (U 2 g) w a w' a') : cost_structure g (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e (K := Ω) a) (fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure.e (K := Ω) a') := fun P p => by
  have l := U_succ_lower_bound 0 g
  have := equiv_relation_transfer S_k (g := U 1 g) (by rwa [U_iterate_add]) P 0 (p.mono (U_lower_bound 1 g)) (zero_polynomial_valuation_bound (by simp at l; omega))
  rw [map_zero, map_zero] at this
  exact this
end

def complex_family_is_encodable (Ω σ : Type) : Type := σ → Ω
instance [Fintype σ] : fast_growing_bounds_algebraic.FiniteDimAlgebraicClosure Ω (complex_family_is_encodable Ω σ) := ⟨σ, Equiv.refl _⟩

variable [Fintype σ] [Fintype κ] (c : card σ + card κ ≤ g)
include c
theorem valuation_subring_extension_algebraic_dependence_decomposition {O O' : ValuationSubring Ω} {z z' : σ → Ω} (w : κ → Ω) (o : O ≠ ⊤) (o' : O' ≠ ⊤) (h : valuation_order_equivalence_effective_complexity_bounds (U 3 g) O z O' z') :
    ∃ w', valuation_order_equivalence_effective_complexity_bounds g O (Sum.elim z w) O' (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 1 g := U_succ_lower_bound 0 g
  obtain ⟨w', e⟩ := (S_k Ω σ κ g c ‹_›).2.1 (complex_family_is_encodable Ω σ) (complex_family_is_encodable Ω κ) (U 1 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) ⟨O, o⟩ z ⟨O', o'⟩ z' (criterion S_k (h.prop_antitone_in_c (lie_ideal_dimension_bounds (A_le_U_shift le_rfl)))) w
  exact ⟨w', equiv_relation_transfer S_k e⟩

theorem dependence_extension (binomial_poly_def : ranking_property) {z z' : σ → Ω} (w : κ → Ω) (h : cost_structure (U 6 g) z z') : ∃ w' : κ → Ω, cost_structure g (Sum.elim z w) (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 2 g := U_succ_lower_bound 1 g
  have l' : g + 65536 ≤ U 4 g := U_succ_lower_bound 3 g
  have m : U 1 (fast_growing_bounds_algebraic.A 1 (U 2 g)) ≤ U 4 g := lie_ideal_dimension_bounds (A_le_U_shift le_rfl)
  obtain ⟨w', e⟩ := (S_k Ω σ κ g c ‹_›).1 (complex_family_is_encodable Ω σ) (complex_family_is_encodable Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) () z () z' (criterion S_k fun P Q p q => by
      have := h (P - Q) ((sub_2 (σ := σ) binomial_poly_def (by omega) (p.mono m) (q.mono m)).mono (lie_ideal_dimension_bounds le_rfl))
      rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
      exact this) w
  exact ⟨w', equiv_implies_dependence S_k e⟩

theorem leaf_2 [Uncountable Ω] {S : Set (σ ⊕ κ → Ω)} (d : set_closed_under_vanishing_equivalence g S) {a : σ → Ω} {b : κ → Ω} (h : Sum.elim a b ∈ S) :
    (∃ b', Sum.elim a b' ∈ S ∧ ∀ j, dependent_on_subset (U 5 g) a (b' j)) ∧
      ({b' | Sum.elim a b' ∈ S}.Countable → (∀ j, dependent_on_subset (U 5 g) a (b j)) ∧ {b' | Sum.elim a b' ∈ S}.ncard ≤ U 4 g) := by
  have l : g + 65536 ≤ U 2 g := U_succ_lower_bound 1 g
  have r : ∀ b : κ → Ω, fast_growing_bounds_algebraic.option_eval_logheight Ω (α := complex_family_is_encodable Ω σ) (β := complex_family_is_encodable Ω κ) (fast_growing_bounds_algebraic.A 2 (U 2 g)) a b → ∀ j, dependent_on_subset (U 5 g) a (b j) := fun b t j => by
    obtain ⟨P, p, e, t, n⟩ := t j
    obtain ⟨Q, q, rfl⟩ := val_tendsto_inf S_k p
    rw [eval_comp_ring_hom] at e n
    exact ⟨Q, q.mono (lie_ideal_dimension_bounds (A_le_U_shift le_rfl)), e, t, n⟩
  obtain ⟨⟨b', m, t⟩, u⟩ := (S_k Ω σ κ g c ‹_›).2.2.1 ‹_› (complex_family_is_encodable Ω σ) (complex_family_is_encodable Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) (fun _ x => Sum.elim x.1 x.2 ∈ S) (fun _ x _ y e => d _ _ (equiv_implies_dependence S_k e)) () a b h
  exact ⟨⟨b', m, r b' t⟩, fun k => ⟨r b (u k).1, (u k).2.trans (A_le_U_shift le_rfl)⟩⟩

omit c [IsAlgClosed Ω] S_k [Fintype σ] in
theorem density_shift {S : Set (σ → Ω)} (d : set_closed_under_vanishing_equivalence g S) : set_closed_under_vanishing_equivalence (g + 1) {x : Empty ⊕ σ → Ω | x ∘ Sum.inr ∈ S} := fun x y e => d _ _ fun P p => by
  simpa only [aeval_rename] using e _ ((p.mono g.le_succ).multi_poly_index_map (by omega) Sum.inr_injective)

omit c [IsAlgClosed Ω] in
theorem frame_point_map (binomial_poly_def : ranking_property) (c : card σ ≤ g) (z : σ → Ω) : ∃ a : σ → dual_algebraic_closure_Q, (∀ i, dimension_parameters (U 7 g) (a i)) ∧ cost_structure g z a := by
  obtain ⟨Ω', _, _, _, _, ⟨f⟩, -⟩ := sigma_tendsto_at_top Ω Ω
  have l : g + 65536 ≤ U 1 g := U_succ_lower_bound 0 g
  obtain ⟨b, m, r⟩ := (leaf_2 S_k (σ := Empty) (κ := σ) (by simp; omega) (density_shift (S := {x : σ → Ω' | cost_structure g z x}) fun _ _ e h => cost_structure.trans h e)
    (a := Empty.elim) (b := f ∘ z) (cost_structure.map f z)).1
  choose a n e using fun j => (r j).small binomial_poly_def ((Nat.le_add_left 1 g).trans (U_lower_bound _ _))
  obtain rfl : b = Algebra.ofId dual_algebraic_closure_Q Ω' ∘ a := (funext e).symm
  exact ⟨a, fun i => (n i).mono (lie_ideal_dimension_bounds (lie_ideal_dimension_bounds (b := 1) (c := 6) (by omega))), cost_structure.trans m (cost_structure.map _ a).symm⟩

end algebraic_dependence_decomposition
open algebraic_dependence_decomposition
theorem main_result_effective_bounds_proofs (S_k : effective_field_structure) (binomial_poly_def : ranking_property) : effective_transfer_property := fun F σ κ _ _ _ _ g c _ => by
  have l : g + 65536 ≤ U 1 g := U_succ_lower_bound 0 g
  refine ⟨fun L _ _ z z' w h => ?_, fun z => (frame_point_map S_k binomial_poly_def (by omega) z).imp fun _ p => ⟨fun i => (p.1 i).mono U_monotone, p.2⟩,
    fun S d pull_preserves_finite_type => ?_, fun O O' z z' w o o' h => valuation_subring_extension_algebraic_dependence_decomposition S_k c w o o' (h.prop_antitone_in_c U_monotone)⟩
  · obtain ⟨Ω, _, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := sigma_tendsto_at_top L F
    obtain ⟨b, e⟩ := dependence_extension S_k c binomial_poly_def (f ∘ w) (((cost_structure.map f z).symm.trans (h.prop_antitone_in_c U_monotone)).trans (cost_structure.map f' z'))
    obtain ⟨b', m, r⟩ := (leaf_2 S_k c (S := {x | cost_structure g (Sum.elim (f ∘ z) (f ∘ w)) x}) (fun _ _ e h => cost_structure.trans h e) e).1
    choose w' k using fun j => (r j).nat_rank_implies_real_rank f'
    obtain rfl : b' = f' ∘ w' := (funext k).symm
    refine ⟨w', ((cost_structure.map f _).trans ?_).trans (cost_structure.map f' _).symm⟩
    rw [Sum.comp_elim, Sum.comp_elim]
    exact m
  · obtain ⟨Ω, _, _, _, _, -⟩ := sigma_tendsto_at_top dual_algebraic_closure_Q dual_algebraic_closure_Q
    let j := Algebra.ofId dual_algebraic_closure_Q Ω
    have i : Function.Injective fun a : σ → dual_algebraic_closure_Q => j ∘ a := j.toRingHom.injective.comp_left
    have e : {b : σ → Ω | ∃ a ∈ S, cost_structure g a b} = (fun a => j ∘ a) '' S := by
      refine Set.Subset.antisymm (fun b ⟨a, m, s⟩ => ?_) (by rintro _ ⟨a, m, rfl⟩; exact ⟨a, m, cost_structure.map j a⟩)
      obtain ⟨R, r, t⟩ := ((Filter.eventually_ge_atTop g).and ((Filter.eventually_all_finite pull_preserves_finite_type).2 fun a _ =>
        Filter.eventually_all.2 fun i => eventually_multivar_poly_property (X i - C (a i)))).exists
      obtain ⟨a', -, s'⟩ := frame_point_map S_k binomial_poly_def (g := R) (by omega) b
      have m' := d _ _ (s.trans (s'.prop_antitone_in_c r)) m
      refine ⟨a', m', funext fun i => ?_⟩
      have := (s' _ (t a' m' i)).2 (by simp)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
      exact this.symm
    have k := fun a (m : a ∈ S) => (leaf_2 S_k (σ := Empty) (κ := σ) (by simp; omega) (density_shift (S := {b : σ → Ω | ∃ a ∈ S, cost_structure g a b})
      fun _ _ e ⟨a, m, h⟩ => ⟨a, m, h.trans e⟩) (a := Empty.elim) (b := j ∘ a) ⟨a, m, cost_structure.map j a⟩).2
        (show {b : σ → Ω | ∃ a ∈ S, cost_structure g a b}.Countable from e ▸ (pull_preserves_finite_type.image _).countable)
    refine ⟨?_, fun a m x => ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, m⟩
      · simp
      · rw [← Set.ncard_image_of_injective S i, ← e]
        exact (k a m).2.trans (lie_ideal_dimension_bounds (b := 1) (by omega))
    · obtain ⟨b, n, h⟩ := ((k a m).1 x).small binomial_poly_def ((Nat.le_add_left 1 g).trans (U_lower_bound _ _))
      rw [← j.toRingHom.injective h]
      exact n.mono (lie_ideal_dimension_bounds (lie_ideal_dimension_bounds (b := 1) (c := 6) (by omega)))

end effective_complexity_bounds.K
