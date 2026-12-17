import Proofs.degree_finrank_bounds
import Proofs.iterated_ackermann_bounds
import Proofs.finset_card_rank_bound
import Proofs.mv_poly_zero_set_transfer
import Proofs.ideal_valuation_degree_bounds

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.polynomial_representation_degree.Y
open MvPolynomial Set IntermediateField
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open effective_complexity_bounds (monomial_product_eval_multilinear_expansion_and_weighted_bounds cost_structure U)
open Fintype (card)
open transcendence_main_conjectures.valuation_height_quasi_finite.S (gen eval_gen_monomial)
open transcendence_main_conjectures.S (relative_trdeg_of_embeddings minpoly_nat_degree_degree_finrank_bounds)
open transcendence_main_conjectures.W (iterated_ack bounded_by_m)

section fn
variable {L ω μ : Type} [Field L] [Algebra dual_algebraic_closure_Q L] {g j j' : ℕ} {f f' : (ω → L) → L}
def approximation_transfer_3 (g j : ℕ) (f : (ω → L) → L) : Prop := ∃ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U j g) P ∧ ∀ z, aeval z P = f z
theorem approximation_transfer_3.mono (h : approximation_transfer_3 g j f) (e : j ≤ j' := by omega) : approximation_transfer_3 g j' f := h.imp fun _ p => ⟨p.1.mono (effective_complexity_bounds.U_monotone e le_rfl), p.2⟩
theorem approximation_transfer_3.block_to_move (h : 2 ≤ g) (i : ω) : approximation_transfer_3 g j fun z : ω → L => z i := ⟨X i, effective_complexity_bounds.mvpoly_variable_in_norm_set (h.trans (effective_complexity_bounds.U_lower_bound _ _)) i, fun z => aeval_X z i⟩
theorem approximation_transfer_3.joint_filter (h : approximation_transfer_3 g j f) {z z' : ω → L} (s : cost_structure (U j g) z z') : f z = 0 ↔ f z' = 0 := let ⟨P, a, b⟩ := h; b z ▸ b z' ▸ s P a
variable [Fintype ω] (binomial_poly_def : effective_complexity_bounds.ranking_property)
include binomial_poly_def
theorem approximation_transfer_3.sigma_tendsto_at_top [Fintype μ] (c : card ω + card μ ≤ g) {f : μ → (ω → L) → L} (h : ∀ l, approximation_transfer_3 g j (f l)) :
    approximation_transfer_3 g (j + 1) (fun z => ∑ l, f l z) ∧ approximation_transfer_3 g (j + 1) fun z => ∏ l, f l z := by
  choose P a b using h
  have := (binomial_poly_def L ω μ _ (c.trans (effective_complexity_bounds.U_lower_bound j g))).2.1 P a
  exact ⟨⟨_, this.1.mono (effective_complexity_bounds.lie_ideal_dimension_bounds le_rfl), fun z => by simp only [map_sum, b]⟩, _, this.2.mono (effective_complexity_bounds.lie_ideal_dimension_bounds le_rfl), fun z => by simp only [map_prod, b]⟩
theorem approximation_transfer_3.mul (c : card ω + 2 ≤ g) (h : approximation_transfer_3 g j f) (h' : approximation_transfer_3 g j f') : approximation_transfer_3 g (j + 1) fun z => f z * f' z := by
  simpa using (approximation_transfer_3.sigma_tendsto_at_top (μ := Fin 2) binomial_poly_def (by simpa) (f := ![f, f']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).2
theorem approximation_transfer_3.pow {n : ℕ} (c : card ω + n ≤ g) (h : approximation_transfer_3 g j f) : approximation_transfer_3 g (j + 1) fun z => f z ^ n := by
  simpa using (approximation_transfer_3.sigma_tendsto_at_top (μ := Fin n) binomial_poly_def (by simpa) (f := fun _ => f) fun _ => h).2
end fn

section linear_form_of_set
variable {K L ν : Type} [Field K] [Field L] [Algebra K L] (V : Finset (ν →₀ ℕ))
abbrev monomial_eval_polynomial_representation_degree (ξ : ν → L) (l : V) : L := l.1.prod fun i e => ξ i ^ e
def linear_form_of_set (c : V → K) : MvPolynomial ν K := ∑ l : V, monomial l.1 (c l)
theorem aeval_linear_form_polynomial_representation_degree (c : V → K) (ξ : ν → L) : aeval ξ (linear_form_of_set V c) = ∑ l, c l • monomial_eval_polynomial_representation_degree V ξ l := by
  simp only [linear_form_of_set, map_sum, aeval_monomial, Algebra.smul_def]
theorem coeff_linear_form (c : V → K) (l : V) : (linear_form_of_set V c).coeff l = c l := by
  classical
  simp [linear_form_of_set, coeff_monomial]
theorem coeff_linear_form_outside (c : V → K) {α : ν →₀ ℕ} (h : α ∉ V) : (linear_form_of_set V c).coeff α = 0 := by
  classical
  rw [linear_form_of_set, coeff_sum]
  exact Finset.sum_eq_zero fun l _ => (coeff_monomial _ _ _).trans (ite_eq_right fun e : l.1 = α => h (e ▸ l.2))
theorem total_degree_linear_form_bound [Fintype ν] (c : V → K) {n : ℕ} (h : ∀ l ∈ V, ∑ i, l i ≤ n) : (linear_form_of_set V c).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun l _ => (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (h _ l.2))
theorem degree_of_linear_form_bound (c : V → K) {i : ν} {n : ℕ} (h : ∀ l ∈ V, l i ≤ n) : (linear_form_of_set V c).degreeOf i ≤ n :=
  degreeOf_le_iff.2 fun m a => h m (by_contra fun r => mem_support_iff.1 a (coeff_linear_form_outside V c r))
theorem sup_2 [Fintype ν] {a : MvPolynomial ν K} {n : ℕ} (h : a.totalDegree ≤ n) : ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun γ m =>
  (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)

theorem fin [Fintype ν] {N d n : ℕ} (h : d ≤ N) (hV : ∀ l ∈ V, ∑ i, l i ≤ n) (ξ : ν → L) (c : Option (Option (Fin d)) → V → K) (b : ∑ l, c none l • monomial_eval_polynomial_representation_degree V ξ l ≠ 0) {Φ : K → Prop}
    (z : Φ 0) (y : ∀ o l, Φ (c o l)) : ∃ a : Option (Fin (N + 1)) → MvPolynomial ν K, (∀ o, (a o).totalDegree ≤ n ∧ ∀ α, Φ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
      adjoin K (range (relative_trdeg_of_embeddings (monomial_eval_polynomial_representation_degree V ξ) c)) = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin d)) (β := Fin (N + 1)) (by simpa)
  refine ⟨fun o => linear_form_of_set V (c (o.map (Function.invFun e))), fun o => ⟨total_degree_linear_form_bound V _ hV, fun α => ?_⟩, (aeval_linear_form_polynomial_representation_degree V _ ξ).trans_ne b, congrArg _ ?_⟩
  · by_cases m : α ∈ V
    exacts [(congrArg Φ (coeff_linear_form V _ ⟨α, m⟩)).mpr (y _ _), (congrArg Φ (coeff_linear_form_outside V _ m)).mpr z]
  · simp only [aeval_linear_form_polynomial_representation_degree]
    exact ((Function.invFun_surjective e.injective).range_comp _).symm

theorem minimal_prime_zero_locus_membership [IsAlgClosed K] [Finite ν] {S : Set (ν → K)} {p : ν → K} (m : p ∈ S) : ∃ q ∈ (vanishingIdeal K S).minimalPrimes, p ∈ zeroLocus K q ∧ special_subvariety_dynamical_conjectures.is_prime_variety univ (zeroLocus K q) := by
  obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := K) (singleton_subset_iff.2 m))
  have n : p ∈ zeroLocus K q := fun A r => b r p rfl
  have h := a.1.1
  exact ⟨q, a, n, ⟨q, Set.ext fun x => ⟨fun r => ⟨trivial, r⟩, fun r => r.2⟩⟩, ⟨p, n⟩, fun A A' r =>
    (h.mem_or_mem ((IsPrime.vanishingIdeal_zeroLocus (K := K) q).le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩

theorem valuation_reduced_set [CharZero K] (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) {μ : Type} {Γ : MvPolynomial ν K → Prop} {Ψ : (Option μ → MvPolynomial ν K) → Prop}
    (H : ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), (∀ P, aeval ξ P = 0 ↔ Γ P) → adjoin K (range ξ) = ⊤ → ∀ W : IntermediateField K L, GT.transcendence_basis_derivation_property K W →
      ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)))
    (ξ : ν → L) (val_polynomial_sup : ∀ P, aeval ξ P = 0 ↔ Γ P) (W : IntermediateField K L) (le : W ≤ adjoin K (range ξ)) (gt : GT.transcendence_basis_derivation_property K W) :
    ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  let η : ν → adjoin K (range ξ) := fun i => ⟨ξ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial ν K, (aeval η P).1 = aeval ξ P := fun P => comp_aeval_apply η (adjoin K (range ξ)).val P
  have j := restrictAlgEquiv le
  have t : adjoin K (range (j : W →ₐ[K] restrict le)) = ⊤ := (congrArg _ j.surjective.range_eq).trans (adjoin_univ _ _)
  obtain ⟨a, a1, a2, a3⟩ := H _ η (fun P => by rw [← val_polynomial_sup, ← e, ZeroMemClass.coe_eq_zero]) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (restrict le)
    (sub K K _ W j gt (by
      obtain ⟨s, hs⟩ := gt.1
      rw [derivation_approximation_framework.field_extension_finitely_generated, ← show (⊤ : IntermediateField K W).map (j : W →ₐ[K] restrict le) = ⊤ from top_le_iff.1 fun x _ => ⟨j.symm x, trivial, j.apply_symm_apply x⟩, ← hs, adjoin_map]
      exact fg_adjoin_of_finite (s.finite_toSet.image _)) ⟨fun x => isAlgebraic_algebraMap (⟨x, t.ge trivial⟩ : adjoin K _)⟩)
  refine ⟨a, a1, fun z => a2 (Subtype.ext ((e _).trans z)), ?_⟩
  rw [← lift_restrict le, a3, lift_adjoin, ← range_comp]
  exact congrArg _ (congrArg _ (funext fun i => by simp only [← e]; rfl))
theorem nz {σ : Type} {v : σ → L} {R : MvPolynomial σ K} (r : reduction_valuation_roth.witt_ideal K v = Ideal.span {R}) (n : ¬ AlgebraicIndependent K v) : R ≠ 0 ∧ aeval v R = 0 :=
  ⟨fun o => n ((RingHom.injective_iff_ker_eq_bot _).2 (r.trans (Ideal.span_singleton_eq_bot.2 o))), r.ge (Ideal.mem_span_singleton_self _)⟩
theorem good_pair_M_positive {w : Option ν → L} {R : MvPolynomial (Option ν) K} (i : AlgebraicIndependent K (w ∘ some)) (n : R ≠ 0) (z : aeval w R = 0) : 0 < R.degreeOf none := by
  refine Nat.pos_of_ne_zero fun e => ?_
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range R some (Option.some_injective _) (by
    rintro (_ | o) m
    exacts [(mem_vars_iff_degreeOf_ne_zero.1 m e).elim, ⟨o, rfl⟩])
  exact n (by rw [algebraicIndependent_iff.1 i Q ((aeval_rename _ _ _).symm.trans z), map_zero])
theorem ite_one_zero {d D e : ℕ} {w : Option (Fin d) → L} (coepp_transfer : ∀ m (f : Option (Fin m) → Option (Fin d)), AlgebraicIndependent K ((w ∘ f) ∘ some) → ¬ AlgebraicIndependent K (w ∘ f) →
      ∃ R, reduction_valuation_roth.witt_ideal K (w ∘ f) = Ideal.span {R} ∧ R.degreeOf none = minpoly_nat_degree_degree_finrank_bounds K (w ∘ f) ∧ R.totalDegree ≤ D) (e0 : 0 < e) (n : ¬ AlgebraicIndependent K w)
    (h : ∀ Q ≠ (0 : MvPolynomial _ K), Q.totalDegree ≤ D → aeval w Q = 0 → e ≤ Q.degreeOf none) : AlgebraicIndependent K (w ∘ some) ∧ e ≤ minpoly_nat_degree_degree_finrank_bounds K w := by
  classical
  have i : ∀ m (f : Fin m → Fin d), f.Injective → AlgebraicIndependent K (w ∘ some ∘ f) := by
    intro m
    induction m with
    | zero => exact fun _ _ => algebraicIndependent_empty_type
    | succ m ih =>
      intro f j
      by_contra c
      have j' := j.comp (_root_.finSuccEquiv m).symm.injective
      have j'' := (Option.some_injective _).comp j'
      have c' : ¬ AlgebraicIndependent K (w ∘ some ∘ f ∘ (_root_.finSuccEquiv m).symm) := fun a => c ((algebraicIndependent_equiv (_root_.finSuccEquiv m).symm).1 a)
      obtain ⟨R, r1, -, real_inequality_convexity⟩ := coepp_transfer m (some ∘ f ∘ (_root_.finSuccEquiv m).symm) (ih ((f ∘ (_root_.finSuccEquiv m).symm) ∘ some) (j'.comp (Option.some_injective _))) c'
      refine (e0.trans_le (h _ ((map_ne_zero_iff _ (rename_injective _ j'')).2 (nz r1 c').1) ((totalDegree_rename_le _ _).trans real_inequality_convexity)
        ((aeval_rename _ _ _).trans (nz r1 c').2))).not_ge (degreeOf_le_iff.2 fun γ a => ?_)
      rw [support_rename_of_injective j''] at a
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 a
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).le
  obtain ⟨R, r1, r2, real_inequality_convexity⟩ := coepp_transfer d id (i d id Function.injective_id) n
  exact ⟨i d id Function.injective_id, (h R (nz r1 n).1 real_inequality_convexity (nz r1 n).2).trans r2.le⟩
end linear_form_of_set

variable {K L ι : Type} [Field K] [Field L] [Algebra dual_algebraic_closure_Q K] [Algebra K L] [Algebra dual_algebraic_closure_Q L] [IsScalarTower dual_algebraic_closure_Q K L]
theorem ev {ν : Type} (z : ι → K) (x : ν → L) (A : MvPolynomial (ι ⊕ ν) dual_algebraic_closure_Q) :
    aeval x (aeval (Sum.elim (C ∘ z) X : _ → MvPolynomial ν K) A) = aeval (Sum.elim (algebraMap K L ∘ z) x) A :=
  (comp_aeval_apply _ ((aeval x : _ →ₐ[K] L).restrictScalars dual_algebraic_closure_Q) A).trans (congrArg (aeval · A) (funext fun o => by cases o <;> simp))
theorem step_indicator_diff_orthogonal_pair_lattice_steps {N s : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) dual_algebraic_closure_Q)} (hT : ∀ A ∈ T, monomial_product_eval_multilinear_expansion_and_weighted_bounds s A) (κ : ι → K) : derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate s {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0} := by
  refine ⟨aeval (Sum.elim (C ∘ κ) X) '' T, forall_mem_image.2 fun A m => le_trans ?_ (hT A m).1, Set.ext fun x =>
    ⟨fun h => forall_mem_image.2 fun A m => (ev κ x A).trans (h A m), fun h A m => (ev κ x A).symm.trans (h _ ⟨A, m, rfl⟩)⟩⟩
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m a => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (by cases i <;> simp))).trans (le_totalDegree a))

variable [IsAlgClosed K] [Fintype ι] {N g : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) dual_algebraic_closure_Q)} {κ : ι → K} {ξ : Fin N → L} (binomial_poly_def : effective_complexity_bounds.ranking_property) (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property) (hT : ∀ A ∈ T, monomial_product_eval_multilinear_expansion_and_weighted_bounds g A)
  (val_polynomial_sup : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 ↔ ∀ x ∈ {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}, eval x P = 0)
include arbitrary_element_extension hT val_polynomial_sup
theorem generic_point_preservation {π : Type} [Fintype π] (c : card (ι ⊕ π) + card (Fin N) ≤ g) (o : 1 ≤ g) {p p' : π → K} (h : cost_structure (U 9 g) (Sum.elim κ p) (Sum.elim κ p')) :
    cost_structure g (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) := by
  have key : ∀ {p p' : π → K}, cost_structure (U 9 g) (Sum.elim κ p) (Sum.elim κ p') → ∀ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P → aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) P = 0 →
      aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) P = 0 := fun {p p'} h P a e => by
    obtain ⟨x, s⟩ := (arbitrary_element_extension K _ _ g c ‹_›).1 L (algebraMap K L ∘ Sum.elim κ p) _ ξ ((effective_complexity_bounds.cost_structure.map (IsScalarTower.toAlgHom dual_algebraic_closure_Q K L) _).symm.trans h)
    refine (s P a).2 ((ev (Sum.elim κ p') x P).symm.trans ((val_polynomial_sup _).1 ((ev (Sum.elim κ p') ξ P).trans e) x fun A m => ?_))
    have := (s _ ((hT A m).multi_poly_index_map o (f := Sum.map .inl id) (Sum.inl_injective.sumMap Function.injective_id))).1
    rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at this
    exact this ((ev κ ξ A).symm.trans ((val_polynomial_sup _).2 fun y r => (ev κ y A).trans (r A m)))
  exact fun P a => ⟨key h.symm P a, key h P a⟩

include binomial_poly_def
theorem trace_and_rank_formula {σ : Type} [Fintype σ] (V : Finset (Fin N →₀ ℕ)) (τ : Finset (σ →₀ ℕ)) {D : ℕ} (hV : ∀ l ∈ V, ∑ i, l i ≤ D) (hτ : ∀ γ ∈ τ, ∑ i, γ i ≤ D)
    (c : card ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N) + (card V + card τ + card σ + card (Fin N) + D + 2) ≤ g) {p p' : (Option σ × V) ⊕ τ → K}
    (h : cost_structure (U 18 g) (Sum.elim κ p) (Sum.elim κ p')) (b : ∑ l, p (.inl (none, l)) • monomial_eval_polynomial_representation_degree V ξ l ≠ 0) (n : linear_form_of_set τ (p ∘ .inr) ≠ 0)
    (r : aeval (relative_trdeg_of_embeddings (monomial_eval_polynomial_representation_degree V ξ) fun o l => p (.inl (o, l))) (linear_form_of_set τ (p ∘ .inr)) = 0) :
    ∑ l, p' (.inl (none, l)) • monomial_eval_polynomial_representation_degree V ξ l ≠ 0 ∧ linear_form_of_set τ (p' ∘ .inr) ≠ 0 ∧ aeval (relative_trdeg_of_embeddings (monomial_eval_polynomial_representation_degree V ξ) fun o l => p' (.inl (o, l))) (linear_form_of_set τ (p' ∘ .inr)) = 0 := by
  have u := effective_complexity_bounds.U_lower_bound 9 g
  have s := generic_point_preservation arbitrary_element_extension (fun A m => (hT A m).mono u) val_polynomial_sup (by rw [← Fintype.card_sum]; omega) (by omega) (h.prop_antitone_in_c (effective_complexity_bounds.lie_ideal_dimension_bounds le_rfl))
  have l1 : ∀ {ν : Type} [Fintype ν] {γ : ν →₀ ℕ}, ∑ i, γ i ≤ D → ∀ i, γ i ≤ D := fun h i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  obtain ⟨a, ha, idempotent_commutes_with_a⟩ : ∃ a : Option σ → ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N → L) → L, (∀ o, approximation_transfer_3 g 4 (a o)) ∧
      ∀ o (p : _ → K), a o (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) = ∑ l, p (.inl (o, l)) • monomial_eval_polynomial_representation_degree V ξ l :=
    ⟨fun o z => ∑ l : V, z (.inl (.inr (.inl (o, l)))) * ∏ i, z (.inr i) ^ l.1 i, fun o => (approximation_transfer_3.sigma_tendsto_at_top binomial_poly_def (by omega) fun l => .mul binomial_poly_def (by omega) (.block_to_move (by omega) _)
      (approximation_transfer_3.sigma_tendsto_at_top binomial_poly_def (by omega) fun i => .pow binomial_poly_def (by have := l1 (hV _ l.2) i; omega) (.block_to_move (by omega) _)).2).1, fun o p => by simp [monomial_eval_polynomial_representation_degree, Algebra.smul_def, Finsupp.prod_pow]⟩
  have hH : approximation_transfer_3 g 9 fun z => ∑ γ : τ, z (.inl (.inr (.inr γ))) * ((∏ o, a (some o) z ^ γ.1 o) * a none z ^ (D - ∑ o, γ.1 o)) :=
    (approximation_transfer_3.sigma_tendsto_at_top binomial_poly_def (by omega) fun γ => .mul binomial_poly_def (by omega) (.block_to_move (by omega) _) (.mul binomial_poly_def (by omega)
      (approximation_transfer_3.sigma_tendsto_at_top binomial_poly_def (by omega) fun o => .pow binomial_poly_def (by have := l1 (hτ _ γ.2) o; omega) (ha _)).2 (.pow binomial_poly_def (by omega) (ha _).mono))).1
  have d_n_times_sum_squared_plus_one : ∀ p : (Option σ × V) ⊕ τ → K, ∑ l, p (.inl (none, l)) • monomial_eval_polynomial_representation_degree V ξ l ≠ 0 → (∑ γ : τ, algebraMap K L (p (.inr γ)) * ((∏ o, (∑ l, p (.inl (some o, l)) • monomial_eval_polynomial_representation_degree V ξ l) ^ γ.1 o) *
      (∑ l, p (.inl (none, l)) • monomial_eval_polynomial_representation_degree V ξ l) ^ (D - ∑ o, γ.1 o)) = 0 ↔ aeval (relative_trdeg_of_embeddings (monomial_eval_polynomial_representation_degree V ξ) fun o l => p (.inl (o, l))) (linear_form_of_set τ (p ∘ .inr)) = 0) := fun p b => by
    rw [← mul_eq_zero_iff_left (pow_ne_zero D b) (b := aeval _ _), aeval_linear_form_polynomial_representation_degree, Finset.mul_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Algebra.smul_def, monomial_eval_polynomial_representation_degree, Finsupp.prod_pow]
    simp only [relative_trdeg_of_embeddings, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Function.comp_apply, pow_sub₀ _ b (hτ _ γ.2)]
    ring
  have b' := ((ha none).mono.joint_filter s).not
  have r' := hH.joint_filter s
  simp only [idempotent_commutes_with_a] at b' r'
  refine ⟨b'.1 b, fun z => n (Finset.sum_eq_zero fun γ _ => monomial_eq_zero.2 ?_), (d_n_times_sum_squared_plus_one p' (b'.1 b)).1 (r'.1 ((d_n_times_sum_squared_plus_one p b).2 r))⟩
  exact ((approximation_transfer_3.block_to_move (by omega) (Sum.inr (Sum.inr γ))).joint_filter h).2 ((coeff_linear_form τ (p' ∘ .inr) γ).symm.trans (by rw [z]; rfl))

theorem combined_construction (S_implies : transcendence_main_conjectures.S.principal_ideal_degree_bound) (opaque_result : transcendence_main_conjectures.S.transcendence_basis_embedding_bound) (va : transcendence_main_conjectures.valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme) (c0 : card ι + N ≤ g) (top : adjoin K (range ξ) = ⊤) {W : IntermediateField K L} (gt : GT.transcendence_basis_derivation_property K W) :
    ∃ d ≤ N, ∃ (V : Finset (Fin N →₀ ℕ)) (τ : Finset (Option (Fin d) →₀ ℕ)) (p₀ : (Option (Option (Fin d)) × V) ⊕ τ → K), card ι + card ((Option (Option (Fin d)) × V) ⊕ τ) ≤ iterated_ack 7 12 g ∧
      (∀ l ∈ V, ∑ i, l i ≤ iterated_ack 7 12 g) ∧ (∀ γ ∈ τ, ∑ i, γ i ≤ iterated_ack 7 12 g) ∧ adjoin K (range (relative_trdeg_of_embeddings (monomial_eval_polynomial_representation_degree V ξ) fun o l => p₀ (.inl (o, l)))) = W ∧
      ∀ p, cost_structure (U 27 (iterated_ack 7 12 g)) (Sum.elim κ p₀) (Sum.elim κ p) → let w := relative_trdeg_of_embeddings (monomial_eval_polynomial_representation_degree V ξ) fun o l => p (.inl (o, l)); (∑ l, p (.inl (none, l)) • monomial_eval_polynomial_representation_degree V ξ l ≠ 0 ∧ map (eval p) (gen K _ τ) ≠ 0 ∧
        AlgebraicIndependent K (w ∘ some) ∧ (gen K (Option (Option (Fin d)) × V) τ).degreeOf none ≤ minpoly_nat_degree_degree_finrank_bounds K w) ∧ aeval w (map (eval p) (gen K _ τ)) = 0 := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  obtain ⟨d, diagonal_twist, w, tb, main_conclusion_quotients_generate_valuation_conditions, hw⟩ := opaque_result va K L N g _ ξ (step_indicator_diff_orthogonal_pair_lattice_steps hT κ) val_polynomial_sup top W gt ⟨W.val⟩
  obtain ⟨a, b, a1, box_power, index_three, e⟩ := hw W.val
  obtain ⟨f1, f2, parametric_hypotheses_imply_cardinality_bound⟩ := transcendence_main_conjectures.valuation_height_quasi_finite.S.transcendence_basis_extension_property_quasi_finite_degree_bounds tb main_conclusion_quotients_generate_valuation_conditions
  rw [show W.val ∘ w = _ from funext e] at f1 f2 parametric_hypotheses_imply_cardinality_bound
  clear hw e tb main_conclusion_quotients_generate_valuation_conditions
  have c1 : bounded_by_m 7 4 g ((g + 2) ^ 2 ^ (N + 16)) := .pow (.step_succ .le_of_le_R) (.pow .le_of_le_default (.add .le_of_le_R .le_of_le_default))
  have coepp_transfer := S_implies K L N g _ ξ (step_indicator_diff_orthogonal_pair_lattice_steps hT κ) val_polynomial_sup top _ (le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos (N + 16)).ne' (g + 2)))
  generalize (g + 2) ^ 2 ^ (N + 16) = c at a1 box_power c1 coepp_transfer
  have d1 : bounded_by_m 7 7 g ((N + 1) * (c + 2) ^ N) := .mul (.step_succ .le_of_le_R) (.pow (.step_succ c1) .le_of_le_R)
  generalize (N + 1) * (c + 2) ^ N = D at d1 coepp_transfer
  obtain ⟨V, v1, v2⟩ := transcendence_main_conjectures.valuation_height_quasi_finite.S.box (Fin N) c
  obtain ⟨B, u1, primrec_snd_unpair⟩ := transcendence_main_conjectures.valuation_height_quasi_finite.S.box (Option (Fin d)) D
  simp only [Fintype.card_option, Fintype.card_fin] at primrec_snd_unpair v2
  have v3 : bounded_by_m 7 9 g V.card := (v2.trans_le (Nat.choose_le_pow _ _)).trans (bounded_by_m.pow (.add c1.mono .le_of_le_R) .le_of_le_R)
  have witt_vector_generator_root_height_bounds_3_2 : bounded_by_m 7 9 g B.card := (primrec_snd_unpair.trans_le (Nat.choose_le_pow _ _)).trans (bounded_by_m.pow (.add d1 (.step_succ .le_of_le_R)) (.step_succ .le_of_le_R))
  have z : bounded_by_m 7 12 g ((d + 1 + 1) * V.card + 20 * iterated_ack 7 9 g + 9) := .add (.add (.mul (.step_succ (.step_succ .le_of_le_R)) v3) (.mul .le_of_le_default le_rfl)) .le_of_le_default
  have c2 : bounded_by_m 7 9 g c := c1.mono
  have d2 : bounded_by_m 7 9 g D := d1.mono
  have g2 : bounded_by_m 7 9 g g := .le_of_le_R
  dsimp only [bounded_by_m] at v3 witt_vector_generator_root_height_bounds_3_2 z c2 d2 g2
  generalize iterated_ack 7 12 g = G at z ⊢
  generalize iterated_ack 7 9 g = y at v3 witt_vector_generator_root_height_bounds_3_2 z c2 d2 g2
  have k : ∀ Q : MvPolynomial (Option (Fin d)) K, Q.totalDegree ≤ D → card Q.support ≤ y := fun Q h =>
    (Fintype.card_coe _).trans_le ((Finset.card_le_card fun γ m => (u1 γ).2 (sup_2 h γ m)).trans witt_vector_generator_root_height_bounds_3_2)
  have t := fun Q (h : totalDegree Q ≤ D) => @trace_and_rank_formula K L ι _ _ _ _ _ _ _ _ N G T κ ξ binomial_poly_def arbitrary_element_extension (fun A m => (hT A m).mono (by omega)) val_polynomial_sup _ _ V Q.support y (fun l m => ((v1 l).1 m).trans c2)
    (sup_2 (h.trans d2)) (by have := k Q h; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]; omega)
  obtain ⟨R, r1, r2, real_inequality_convexity⟩ := coepp_transfer _ a b a1 box_power f1 f2
  have index_map_fin2_to_fin7 : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [box_power, a1 o]
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ R.support → K, (∀ o, ∑ l : V, p (.inl (o, l)) • monomial_eval_polynomial_representation_degree V ξ l = aeval ξ (o.elim b a)) ∧ linear_form_of_set _ (p ∘ .inr) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => transcendence_main_conjectures.valuation_height_quasi_finite.S.aeval_support_subset_expansion V (R := o.elim b a) (fun γ m => (v1 γ).2 (sup_2 (index_map_fin2_to_fin7 o) γ m)) ξ,
      transcendence_main_conjectures.valuation_height_quasi_finite.S.rep _ subset_rfl⟩
  have q : relative_trdeg_of_embeddings (monomial_eval_polynomial_representation_degree V ξ) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b := funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  rw [← q] at f1 f2 parametric_hypotheses_imply_cardinality_bound r1
  have k' : card (ι ⊕ (Option (Option (Fin d)) × V) ⊕ R.support) + y ≤ G := by
    have := k R real_inequality_convexity
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]
    omega
  refine ⟨d, diagonal_twist, V, _, p, Fintype.card_sum.ge.trans (le_self_add.trans k'), fun l m => ((v1 l).1 m).trans (by omega), sup_2 (real_inequality_convexity.trans (by omega)), parametric_hypotheses_imply_cardinality_bound, fun p' h => ?_⟩
  obtain ⟨n0, n1⟩ := nz r1 f2
  obtain ⟨b', n', r'⟩ := t R real_inequality_convexity (h.prop_antitone_in_c effective_complexity_bounds.U_monotone) ((p1 none).trans_ne index_three) (p2.trans_ne n0) (p2.symm ▸ n1)
  have := ite_one_zero (D := D) (fun m f => ?_) (good_pair_M_positive f1 n0 n1) (fun i => n' (algebraicIndependent_iff.1 i _ r')) fun Q n h' r => ?_
  · rw [eval_gen_monomial]
    exact ⟨⟨b', n', this.1, (transcendence_main_conjectures.valuation_height_quasi_finite.S.gen_degree_bound _ fun γ m => monomial_le_degreeOf none m).trans this.2⟩, r'⟩
  · have := coepp_transfer _ (fun o => linear_form_of_set V fun l => p' (.inl (some (f o), l))) (linear_form_of_set V fun l => p' (.inl (none, l))) (fun o => total_degree_linear_form_bound V _ fun l => (v1 l).1) (total_degree_linear_form_bound V _ fun l => (v1 l).1)
    simp only [aeval_linear_form_polynomial_representation_degree] at this
    exact this
  obtain ⟨x, s⟩ := (arbitrary_element_extension K _ Q.support (U 18 G) ((Nat.add_le_add_left (k Q h') _).trans (k'.trans (effective_complexity_bounds.U_lower_bound _ _))) ‹_›).1 K _ _ (fun γ => Q.coeff γ) (h.symm.prop_antitone_in_c (effective_complexity_bounds.lie_ideal_dimension_bounds le_rfl))
  have e := transcendence_main_conjectures.valuation_height_quasi_finite.S.rep (R := Q) _ subset_rfl
  obtain ⟨-, m, m'⟩ := t Q h' (p := Sum.elim (p' ∘ .inl) fun γ => Q.coeff γ) (p' := Sum.elim (p ∘ .inl) x) (fun P a => by
    have := s _ (a.multi_poly_index_map (le_trans (by omega) (effective_complexity_bounds.U_lower_bound _ G)) (f := Sum.elim (.inl ∘ .inl) (Sum.elim (.inl ∘ .inr ∘ .inl) .inr)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp))
    rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim] at this) b' (e.trans_ne n) ((congrArg _ e).trans r)
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.1 (r1.le m')
  refine le_trans ?_ (degree_of_linear_form_bound _ (Sum.elim (p ∘ .inl) x ∘ .inr) fun γ a => monomial_le_degreeOf none a)
  rw [hH, degreeOf_mul_eq n0 (right_ne_zero_of_mul (hH ▸ m))]
  exact le_self_add
end transcendence_main_conjectures.polynomial_representation_degree.Y
