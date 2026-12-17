module
public import Proofs.commuting_derivations_height
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval curried_module independent_under_derivations)

section Word
variable {K : Type} [Field K] [CharZero K]

private theorem iterated_derivation_succ {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    product_eval u x = u 0 (product_eval (fun j => u j.succ) x) := by
  simp [product_eval, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]

private theorem iterated_derivation_mul_constant_derivation_lift_properties {m : ℕ} (u : Fin m → Derivation ℚ K K) {c : K} (hc : ∀ j, u j c = 0)
    (x : K) :
    product_eval u (c * x) = c * product_eval u x := by
  induction m with
  | zero => simp [product_eval]
  | succ m ih =>
    rw [iterated_derivation_succ, iterated_derivation_succ, ih (fun j => u j.succ) (fun j => hc _), Derivation.leibniz, hc 0]
    simp

private theorem iterated_derivation_linear_combination_vanishing {r m : ℕ} (v : Fin r → Derivation ℚ K K) (a : Fin m → Fin r)
    {τ : Type} [Fintype τ] (c x : τ → K) (hc : ∀ l b, v b (c l) = 0) (h : ∑ l, c l * x l = 0) :
    ∑ l, c l * product_eval (v ∘ a) (x l) = 0 := by
  have h' := congrArg (product_eval (v ∘ a)) h
  rw [map_sum, map_zero] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun l _ => (iterated_derivation_mul_constant_derivation_lift_properties (v ∘ a) (fun j => hc l (a j)) (x l)).symm

omit [CharZero K] in
private theorem algebraic_independence_monomial_coefficients {R : Type} [CommRing R] [Algebra R K] {n k : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent R t) (c : (Fin n → Fin k) → R)
    (h : ∑ l, algebraMap R K (c l) * curried_module t l = 0) : c = 0 := by
  classical
  let f : (Fin n → Fin k) → (Fin n →₀ ℕ) := fun l =>
    Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
  have hf : Function.Injective f := by
    intro l l' e
    funext j
    exact Fin.ext (by simpa [f] using DFunLike.congr_fun e j)
  let P : MvPolynomial (Fin n) R := ∑ l, MvPolynomial.monomial (f l) (c l)
  have hP : MvPolynomial.aeval t P = 0 := by
    rw [← h]
    simp only [P, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, curried_module]
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.1 ht (hP.trans (map_zero _).symm)
  funext l
  have e := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (f l)) hP0
  simpa only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hf.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using e

end Word

private theorem finite_set_injection_from_cardinality {α : Type} {S : Set α} (hS : S.Finite) {n : ℕ}
    (h : n ≤ S.ncard) :
    Nonempty (Fin n ↪ S) := by
  have : Finite S := hS
  have := Fintype.ofFinite S
  refine Function.Embedding.nonempty_of_card_le ?_
  rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]


private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : bounded_dependence_with_constant a y x) (hab : a ≤ b) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, h_alg_indep_apply, ⟨total_coeff_degree, hsum⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, h_alg_indep_apply, ⟨total_coeff_degree.trans hab, hsum.trans (Nat.pow_le_pow_right two_pos hab)⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

private theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {a b : ℕ} (h : X.size_bound_class a) (hab : a ≤ b) : X.size_bound_class b := by
  have h' : basis_structure a X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := h
  exact ⟨h'.indep, h'.base, h'.top, h'.card_le.trans hab, fun j => approximation_monotone_in_degree_approximation_ring_operations (h'.size.1 j) hab,
    fun l => approximation_monotone_in_degree_approximation_ring_operations (h'.size.2.1 l) hab, fun i => approximation_monotone_in_degree_approximation_ring_operations (h'.size.2.2 i) hab⟩

private theorem derivation_count_bounded_by_s (expansion : derivation_span_by_transcendence_basis) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (boolean_component_weight : X.vertical_independent g v) : r ≤ X.s := by
  classical
  have h_deformation : Set.range v ≤ Submodule.span X.K
      ((Finset.univ.image X.D : Finset (Derivation ℚ X.K X.K)) : Set (Derivation ℚ X.K X.K)) := by
    rintro _ ⟨a, rfl⟩
    rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ (v a) (boolean_component_weight.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span' v boolean_component_weight.2.1 _ h_deformation
  rw [Cardinal.mk_fin] at h
  have h' : (Finset.univ.image X.D).card ≤ X.s := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin X.s))) (f := X.D)
  have h2 : (r : Cardinal) ≤ (X.s : Cardinal) :=
    h.trans (Nat.cast_le.2 (le_trans (Fintype.card_coe _).le h'))
  exact_mod_cast h2

private theorem algebraic_independence_from_vanishing_system (X : filtration_data_structure_submodule_filtration_floor_decomposition) {r k : ℕ} (hrs : r ≤ X.s) {σ : Type} [Finite σ]
    (Z : σ → X.K) (hrel : ∀ i : Fin (r + 1) → Fin X.s, ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧
      (∀ l, c l ∈ Set.range Z) ∧ ∑ l, c l * curried_module (X.T ∘ i) l = 0) :
    ∃ t : Fin (X.s - r) → X.K, AlgebraicIndependent X.κ t ∧ ∀ j, t j ∈ Set.range Z := by
  classical
  obtain ⟨u, hu⟩ := (AlgebraicIndependent.matroid X.κ X.K).exists_isBasis (Set.range Z)
  obtain ⟨hui, h_matroid_basis, matroid_basis_witness⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hu
  have h_finite_range : u.Finite := (Set.finite_range Z).subset h_matroid_basis
  by_cases hcard : X.s - r ≤ u.ncard
  · obtain ⟨e⟩ := finite_set_injection_from_cardinality h_finite_range hcard
    exact ⟨fun j => (e j : X.K), hui.comp e e.injective, fun j => h_matroid_basis (e j).2⟩
  exfalso
  push Not at hcard
  have halg : Algebra.IsAlgebraic (Algebra.adjoin X.κ (u ∪ Set.range X.T)) X.K := by
    have hT := X.basis.isAlgebraic
    exact ⟨fun a => (hT.isAlgebraic a).adjoin_of_forall_isAlgebraic
      (fun x hx => absurd (Set.subset_union_right hx.1) hx.2)⟩
  obtain ⟨B, huB, bound_witness, hB⟩ :=
    exists_isTranscendenceBasis_between u (u ∪ Set.range X.T) Set.subset_union_left hui
  have card_b_le_g : Cardinal.mk B = X.s := by
    rw [hB.cardinalMk_eq_trdeg, ← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have h_b_finite : B.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (card_b_le_g ▸ Cardinal.natCast_lt_aleph0)
  have h_polarization : B.ncard = X.s := by
    rw [← Nat.card_coe_set_eq, Nat.card, card_b_le_g, Cardinal.toNat_natCast]
  have hdiff : r + 1 ≤ (B \ u).ncard := by
    rw [Set.ncard_sdiff huB h_finite_range, h_polarization]
    omega
  obtain ⟨e⟩ := finite_set_injection_from_cardinality (S := B \ u) h_b_finite.sdiff hdiff
  have hT : ∀ j, ∃ i, X.T i = (e j : X.K) := fun j => by
    obtain ⟨h1, h2⟩ := (e j).2
    rcases bound_witness h1 with h | ⟨i, hi⟩
    · exact absurd h h2
    · exact ⟨i, hi⟩
  choose i hi using hT
  let F : Fin (r + 1) ⊕ u → B := Sum.elim (fun j => ⟨e j, (e j).2.1⟩) (Set.inclusion huB)
  have hF : Function.Injective F := by
    rintro (j | x) (j' | x') h <;> have h' := congrArg Subtype.val h <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, Set.coe_inclusion] at h'
    · exact congrArg Sum.inl (e.injective (Subtype.ext h'))
    · exact absurd (show (e j : X.K) ∈ u from h' ▸ x'.2) (e j).2.2
    · exact absurd (show (e j' : X.K) ∈ u from h'.symm ▸ x.2) (e j').2.2
    · exact congrArg Sum.inr (Subtype.ext h')
  have hind : AlgebraicIndependent X.κ (Sum.elim (X.T ∘ i) (fun x : u => (x : X.K))) := by
    have h := hB.1.comp F hF
    convert h using 1
    funext p
    rcases p with j | x
    · simp [F, hi]
    · simp [F]
  have ht := (AlgebraicIndependent.sumElim_iff.1 hind).2
  generalize hR : Set.range (fun x : u => (x : X.K)) = R at ht
  have h_galois_scaling : R = u := hR ▸ Subtype.range_coe
  subst h_galois_scaling
  have ht' := ht.subalgebraAlgebraicClosure
  obtain ⟨c, hc0, h_intro_19, c_witness⟩ := hrel i
  have hmem : ∀ l, c l ∈ Subalgebra.algebraicClosure (Algebra.adjoin X.κ R) X.K :=
    fun l => matroid_basis_witness _ (h_intro_19 l)
  apply hc0
  have h0 := algebraic_independence_monomial_coefficients ht' (fun l => ⟨c l, hmem l⟩) c_witness
  funext l
  exact congrArg Subtype.val (congrFun h0 l)


private theorem nonvanishing_monomial_coefficient_existence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (h_derivation_lift_bound : derivation_valuation_bound_derivation_lift_properties G)
    (short : nonvanishing_minor_existence) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {r g k : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (hX : X.size_bound_class g) (boolean_component_weight : X.vertical_independent g v) (hk : k ≤ g) (hrs : r ≤ X.s) (i : Fin (r + 1) → Fin X.s)
    (hi : ¬ independent_under_derivations v (curried_module (k := k) (X.T ∘ i))) :
    ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧
      ∑ l, c l * curried_module (X.T ∘ i) l = 0 ∧ ∀ l, bounded_dependence_with_constant (G^[7] g) X.y (c l) := by
  classical
  set x : (Fin (r + 1) → Fin k) → X.K := curried_module (k := k) (X.T ∘ i) with h_x_def
  let P : ((Fin (r + 1) → Fin k) → X.K) → Prop := fun c =>
    c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧ ∑ l, c l * x l = 0
  have hex : ∃ n, ∃ c, P c ∧ (Finset.univ.filter fun l => c l ≠ 0).card = n := by
    unfold independent_under_derivations at hi
    push Not at hi
    obtain ⟨c, hcc, hcs, hc0⟩ := hi
    exact ⟨_, c, ⟨hc0, hcc, hcs⟩, rfl⟩
  obtain ⟨c, ⟨hc0, hcc, hcs⟩, hcard⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ c', P c' → Nat.find hex ≤ (Finset.univ.filter fun l => c' l ≠ 0).card :=
    fun c' hc' => Nat.find_min' hex ⟨c', hc', rfl⟩
  obtain ⟨l₀, h_ne_zero_6⟩ := Function.ne_iff.1 hc0
  have hl₀ : c l₀ ≠ 0 := h_ne_zero_6
  set d : (Fin (r + 1) → Fin k) → X.K := fun l => c l * (c l₀)⁻¹ with hd
  have hdc : ∀ l b, v b (d l) = 0 := fun l b => by
    simp [hd, Derivation.leibniz, Derivation.leibniz_inv, hcc]
  have moller_character_formula : d l₀ = 1 := mul_inv_cancel₀ hl₀
  have hds : ∑ l, d l * x l = 0 := by
    have e : ∑ l, d l * x l = (∑ l, c l * x l) * (c l₀)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by simp only [hd]; ring
    rw [e, hcs, zero_mul]
  have h_det_ne_zero_8 : ∀ l, d l ≠ 0 ↔ c l ≠ 0 := fun l => by simp [hd, hl₀]
  let p : (Fin (r + 1) → Fin k) → Prop := fun l => d l ≠ 0 ∧ l ≠ l₀
  let x' : {l // p l} → X.K := fun l => x l
  have hind : independent_under_derivations v x' := by
    intro e valued_unique_under_divisibility transcendence_linear_dependence_from_unique_derivation
    by_contra kernel_nonzero
    let e' : (Fin (r + 1) → Fin k) → X.K := fun l => if h : p l then e ⟨l, h⟩ else 0
    have hsum : ∑ l, e' l * x l = ∑ l : {l // p l}, e l * x' l := by
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun l => e' l * x l)]
      have h2 : ∑ l : {l // ¬ p l}, e' l * x l = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [e', l.2]
      rw [h2, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [e', l.2, x']
    have hP : P e' := by
      refine ⟨?_, fun l b => ?_, hsum.trans transcendence_linear_dependence_from_unique_derivation⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 kernel_nonzero
        intro h0
        apply hl
        have := congrFun h0 l.1
        simpa [e', l.2] using this
      · by_cases h : p l
        · simp only [e', h, dite_true]
          exact valued_unique_under_divisibility _ b
        · simp only [e', h, dite_false, map_zero]
    have hlt : (Finset.univ.filter fun l => e' l ≠ 0).card < Nat.find hex := by
      calc (Finset.univ.filter fun l => e' l ≠ 0).card
          ≤ ((Finset.univ.filter fun l => c l ≠ 0).erase l₀).card := by
            refine Finset.card_le_card fun l hl => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hp : p l := by
              by_contra h
              exact hl (by simp [e', h])
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp.2, (h_det_ne_zero_8 l).1 hp.1⟩
        _ < (Finset.univ.filter fun l => c l ≠ 0).card :=
            Finset.card_erase_lt_of_mem (by simp [hl₀])
        _ = Nat.find hex := hcard
    exact absurd (exists_orthogonal_nilpotent_element e' hP) (not_le.2 hlt)
  obtain ⟨m, a, hm, det_bound_divisibility⟩ := short X.K r {l // p l} v x' hind
  set W : Matrix {l // p l} {l // p l} X.K := Matrix.of fun b l => product_eval (v ∘ a b) (x' l) with hW
  set u : {l // p l} → X.K := fun b => product_eval (v ∘ a b) (x l₀) with hu
  have h_aeval_eq_zero : W.mulVec (fun l : {l // p l} => d l) = -u := by
    funext b
    have h := iterated_derivation_linear_combination_vanishing v (a b) d x hdc hds
    rw [← Fintype.sum_subtype_add_sum_subtype p] at h
    have h2 : ∑ l : {l // ¬ p l}, d l * product_eval (v ∘ a b) (x l) = u b := by
      rw [Fintype.sum_eq_single ⟨l₀, fun h => h.2 rfl⟩]
      · simp [moller_character_formula, u]
      · intro l hl
        have h0 : d l = 0 := by
          by_contra h0
          exact l.2 ⟨h0, fun e => hl (Subtype.ext e)⟩
        simp [h0]
    rw [h2] at h
    simp only [Matrix.mulVec, dotProduct, hW, Matrix.of_apply, Pi.neg_apply]
    have h3 : ∑ l : {l // p l}, product_eval (v ∘ a b) (x' l) * d l =
        ∑ l : {l // p l}, d l * product_eval (v ∘ a b) (x l) := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h3]
    exact eq_neg_of_add_eq_zero_left h
  have h_solution_exists : (fun l : {l // p l} => d l) = (W.det)⁻¹ • Matrix.cramer W (-u) := by
    apply Matrix.mulVec_injective_of_det_ne_zero det_bound_divisibility
    rw [h_aeval_eq_zero, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ det_bound_divisibility, one_smul]
  have hXs : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hX
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk X.K (Fin X.m ⊕ Fin X.s) X.y hXs.indep
  have fin_prod_embedding : ∀ n, G (G^[n] g) = G^[n + 1] g := fun n => (Function.iterate_succ_apply' G n g).symm
  have up : ∀ {n n' : ℕ} {z : X.K}, bounded_dependence_with_constant (G^[n] g) X.y z → n ≤ n' →
      bounded_dependence_with_constant (G^[n'] g) X.y z :=
    fun h hn => approximation_monotone_in_degree_approximation_ring_operations h (hG.iterate_monotone_in_exponent_height_bounds_transfer hn le_rfl)
  have hsg : X.s ≤ g := le_trans (Nat.le_add_left _ _) hXs.card_le
  have witness_3 : Fintype.card (Fin (r + 1) → Fin k) ≤ G g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc k ^ (r + 1) ≤ (g + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have h_card_le_g : Fintype.card {l // p l} ≤ G g :=
    (Fintype.card_subtype_le p).trans witness_3
  have total_coeff_degree : (r + 1) * k ≤ G g :=
    calc (r + 1) * k ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (g + 2) ^ (g + 2) := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hT : ∀ j, bounded_dependence_with_constant (G^[1] g) X.y (X.T j) :=
    fun j => approximation_monotone_in_degree_approximation_ring_operations (hXs.size.2.2 j) (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g)
  have hx : ∀ l, bounded_dependence_with_constant (G^[2] g) X.y (x l) := by
    intro l
    rw [← fin_prod_embedding 1]
    refine (f_is_additive.2.1 E (G^[1] g) (Fin (r + 1))).1 (X.T ∘ i) (x l) (fun j => hT (i j)) ?_
    let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
    refine ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨by simp, by simpa using Nat.one_le_two_pow⟩,
      by simp, ?_⟩
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (l j).2.le]
        _ = (r + 1) * k := by simp
        _ ≤ G^[1] g := total_coeff_degree
    · simp only [MvPolynomial.support_monomial, one_ne_zero, reduceIte, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [f, h_x_def, curried_module]
  have h_intro_42 : ∀ (b : {l // p l}) (l : Fin (r + 1) → Fin k),
      bounded_dependence_with_constant (G^[3] g) X.y (product_eval (v ∘ a b) (x l)) := by
    intro b l
    rw [← fin_prod_embedding 2]
    refine h_derivation_lift_bound X (G^[2] g) (m b) (v ∘ a b) (x l) (structure_degree_bound_monotone hX (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)) ?_ ?_ (hx l)
    · exact ((hm b).le.trans h_card_le_g).trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl)
    · exact fun j => ⟨boolean_component_weight.1 _, fun t => approximation_monotone_in_degree_approximation_ring_operations (boolean_component_weight.2.2 _ t) (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)⟩
  have hneg : ∀ b, bounded_dependence_with_constant (G^[4] g) X.y ((-u) b) := by
    intro b
    rw [← fin_prod_embedding 3]
    exact (f_is_additive.1 E (G^[3] g) _ _ (h_intro_42 b l₀) (h_intro_42 b l₀)).2.2.1
  have card_le_four_2 : Fintype.card {l // p l} ≤ G^[4] g :=
    h_card_le_g.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl)
  have h_det_eq_8 : bounded_dependence_with_constant (G^[5] g) X.y W.det := by
    rw [← fin_prod_embedding 4]
    exact (f_is_additive.2.1 E (G^[4] g) {l // p l}).2 W card_le_four_2 fun b l =>
      up (n' := 4) (h_intro_42 b l) (by norm_num)
  have h_det_eq_5 : ∀ l, bounded_dependence_with_constant (G^[5] g) X.y (W.updateCol l (-u)).det := by
    intro l
    rw [← fin_prod_embedding 4]
    refine (f_is_additive.2.1 E (G^[4] g) {l // p l}).2 _ card_le_four_2 fun b l' => ?_
    by_cases h : l' = l
    · subst h; simpa using hneg b
    · rw [Matrix.updateCol_ne h]
      exact up (n' := 4) (h_intro_42 b l') (by norm_num)
  have hinv : bounded_dependence_with_constant (G^[6] g) X.y (W.det)⁻¹ := by
    rw [← fin_prod_embedding 5]
    exact (f_is_additive.1 E (G^[5] g) _ _ h_det_eq_8 h_det_eq_8).2.2.2.1
  have hint : ∀ n : ℤ, n.natAbs ≤ 1 → bounded_dependence_with_constant (G^[7] g) X.y (n : X.K) := by
    intro n hn
    have h := (f_is_additive.1 E (G^[2] g) _ _ (hx l₀) (hx l₀)).2.2.2.2.2 n (hn.trans Nat.one_le_two_pow)
    rw [fin_prod_embedding 2] at h
    exact up h (by norm_num)
  refine ⟨d, fun h => by simpa [moller_character_formula] using congrFun h l₀, hdc, hds, fun l => ?_⟩
  by_cases hl : p l
  · have e : d l = (W.det)⁻¹ * (W.updateCol ⟨l, hl⟩ (-u)).det := by
      have := congrFun h_solution_exists ⟨l, hl⟩
      rw [Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul] at this
      exact this
    rw [e, ← fin_prod_embedding 6]
    exact (f_is_additive.1 E (G^[6] g) _ _ hinv (up (n' := 6) (h_det_eq_5 _) (by norm_num))).2.1
  · by_cases h0 : l = l₀
    · subst h0
      simpa [moller_character_formula] using hint 1 le_rfl
    · have : d l = 0 := by
        by_contra h
        exact hl ⟨h, h0⟩
      simpa [this] using hint 0 (by simp)


theorem main_result_12 : lift_preserves_derivation_lift_properties_2 := by
  intro expansion short G G' hlift f_is_additive h_derivation_lift_bound X r g k v hX boolean_component_weight hk
  by_cases h : ∃ i : Fin (r + 1) → Fin X.s, independent_under_derivations v (curried_module (k := k) (X.T ∘ i))
  · exact Or.inr h
  left
  push Not at h
  have hrs := derivation_count_bounded_by_s expansion X boolean_component_weight
  choose c hc0 hcc hcs hcz using fun i =>
    nonvanishing_monomial_coefficient_existence hlift.1 f_is_additive h_derivation_lift_bound short X hX boolean_component_weight hk hrs i (h i)
  let Z : (Fin (r + 1) → Fin X.s) × (Fin (r + 1) → Fin k) → X.K := fun p => c p.1 p.2
  obtain ⟨t, ht, t_le_z⟩ := algebraic_independence_from_vanishing_system X hrs Z
    (fun i => ⟨c i, hc0 i, fun l => ⟨(i, l), rfl⟩, hcs i⟩)
  refine ⟨X.s - r, t, Nat.sub_add_cancel hrs, ht, fun j => ?_, fun a j => ?_⟩
  · obtain ⟨⟨i, l⟩, e⟩ := t_le_z j
    rw [← e]
    exact approximation_monotone_in_degree_approximation_ring_operations (hcz i l) (hlift.le le_rfl (by norm_num))
  · obtain ⟨⟨i, l⟩, e⟩ := t_le_z j
    rw [← e]
    exact hcc i l a


end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
