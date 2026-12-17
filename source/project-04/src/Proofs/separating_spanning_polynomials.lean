import Proofs.injective_polynomial_tuple
import Proofs.homogeneous_polynomial_grading

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finsupp_zmod_p K N)}

theorem eval_smul_homogeneous_height_chain_conjectures {σ : Type} {G : MvPolynomial σ K} (h : G.IsHomogeneous m) (c : K) (x : σ → K) :
    eval (c • x) G = c ^ m * eval x G := E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 h c x
theorem eval_bind_free_lattice_evaluation {σ τ : Type} (F : σ → MvPolynomial τ K) (G : MvPolynomial σ K) (x : τ → K) :
    eval x (bind₁ F G) = eval (fun i => eval x (F i)) G := eval₂Hom_bind₁ _ _ _ _
theorem eval_map_ring_hom_height_chain_conjectures {σ : Type} (s : K →+* L) (G : MvPolynomial σ K) (x : σ → K) : eval (s ∘ x) (map s G) = s (eval x G) := by
  rw [eval_map, eval₂_comp]

section
variable {p q : finsupp_zmod_p K N → Prop}
theorem spanning_set_iff_vanishing : span_relation_weighted_sum_generators k X ↔ ∀ (G : birational_change K N) m, G.IsHomogeneous m → m ≤ k → (∀ x ∈ X, eval x G = 0) → G = 0 :=
  ⟨fun h G m a b c => by_contra fun n => h ⟨G, m, n, a, b, fun x y z => z (c x y)⟩,
    fun h ⟨G, m, n, a, b, c⟩ => n (h G m a b fun x y => by_contra (c x y))⟩
theorem exists_nonvanishing_homogeneous.mono (h : exists_nonvanishing_homogeneous k X p) (a : k ≤ l) (b : Y ⊆ X) (c : ∀ x ∈ Y, p x → q x) : exists_nonvanishing_homogeneous l Y q :=
  let ⟨G, m, n, u, v, w⟩ := h
  ⟨G, m, n, u, v.trans a, fun x y z => c x y (w x (b y) z)⟩
theorem separating_of_forall (h : ∀ x ∈ X, p x) : exists_nonvanishing_homogeneous k X p := ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, k.zero_le, fun x y _ => h x y⟩
theorem exists_nonvanishing_homogeneous.ramsey_and (h : exists_nonvanishing_homogeneous k X p) (h' : exists_nonvanishing_homogeneous l X q) : exists_nonvanishing_homogeneous (k + l) X fun x => p x ∧ q x :=
  let ⟨G, m, n, u, v, w⟩ := h
  let ⟨G', m', n', u', v', w'⟩ := h'
  ⟨G * G', m + m', mul_ne_zero n n', u.mul u', add_le_add v v', fun x y z =>
    ⟨w x y (left_ne_zero_of_mul (map_mul (eval x) G G' ▸ z)), w' x y (right_ne_zero_of_mul (map_mul (eval x) G G' ▸ z))⟩⟩
theorem exists_nonvanishing_homogeneous.all {ι : Type} (s : Finset ι) {p : ι → finsupp_zmod_p K N → Prop} (h : ∀ i ∈ s, exists_nonvanishing_homogeneous k X (p i)) :
    exists_nonvanishing_homogeneous (s.card * k) X fun x => ∀ i ∈ s, p i x := by
  induction s using Finset.cons_induction with
  | empty => exact separating_of_forall (by simp)
  | cons a s n ih =>
    exact ((ih fun i b => h i (Finset.mem_cons_of_mem b)).ramsey_and (h a (Finset.mem_cons_self _ _))).mono
      (by rw [Finset.card_cons, add_mul, one_mul]) subset_rfl fun x _ y => (Finset.forall_mem_cons _ _).2 y.symm
theorem span_relation_weighted_sum_generators.mono (h : span_relation_weighted_sum_generators k X) (a : l ≤ k) (b : X ⊆ Y) : span_relation_weighted_sum_generators l Y := fun c => h (c.mono a b fun _ _ => id)
theorem span_relation_weighted_sum_generators.stab_inter (h : span_relation_weighted_sum_generators (k + l) X) (h' : exists_nonvanishing_homogeneous l X p) : span_relation_weighted_sum_generators k {x ∈ X | p x} := fun ⟨G, m, n, u, v, w⟩ =>
  h ((exists_nonvanishing_homogeneous.ramsey_and (p := fun x => eval x G ≠ 0) ⟨G, m, n, u, v, fun _ _ => id⟩ h').mono le_rfl subset_rfl
    fun x y z => w x ⟨y, z.2⟩ z.1)
theorem span_relation_weighted_sum_generators.ex (h : span_relation_weighted_sum_generators k X) (h' : exists_nonvanishing_homogeneous k X p) : ∃ x ∈ X, p x := by
  by_contra! n
  exact h (h'.mono le_rfl subset_rfl n)
theorem span_relation_weighted_sum_generators.smul (h : span_relation_weighted_sum_generators k X) (a : ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • x ∈ Y) : span_relation_weighted_sum_generators k Y :=
  spanning_set_iff_vanishing.2 fun G m u v w => spanning_set_iff_vanishing.1 h G m u v fun x y =>
    let ⟨c, c0, z⟩ := a x y
    (mul_eq_zero.1 ((eval_smul_homogeneous_height_chain_conjectures u c x).symm.trans (w _ z))).resolve_left (pow_ne_zero _ c0)
end

theorem transfer_to_smaller_field {σ : Type} (s : K →+* L) {a : L} (h : a ≠ 0) : ∃ (φ : L →+ K) (Φ : MvPolynomial σ L → MvPolynomial σ K),
    φ a ≠ 0 ∧ (∀ b t, φ (b * s t) = φ b * t) ∧ ∀ H, (∀ μ, (Φ H).coeff μ = φ (H.coeff μ)) ∧
      (∀ m, H.IsHomogeneous m → (Φ H).IsHomogeneous m) ∧ ∀ x, eval x (Φ H) = φ (eval (s ∘ x) H) := by
  classical
  let _ := s.toAlgebra
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K a).1 h)
  have e : ∀ b t, φ (b * s t) = φ b * t := fun b t => by
    rw [mul_comm, mul_comm (φ b)]; exact map_smul φ t b
  have c : ∀ (H : MvPolynomial σ L) μ, (∑ ν ∈ H.support, monomial ν (φ (H.coeff ν))).coeff μ = φ (H.coeff μ) := fun H μ => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with z
    exacts [rfl, by rw [not_not.1 z, map_zero]]
  refine ⟨φ.toAddMonoidHom, _, hφ, e, fun H => ⟨c H, fun m u μ z => u fun y => z (by rw [c, y, map_zero]), fun x => ?_⟩⟩
  rw [eval_eq (s ∘ x), map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [eval_monomial, ← e, map_finsuppProd]
  simp only [map_pow]
  rfl
theorem eval_gen_monomial (s : K →+* L) : span_relation_weighted_sum_generators k ((s ∘ ·) '' X) ↔ span_relation_weighted_sum_generators k X := by
  refine ⟨fun h => spanning_set_iff_vanishing.2 fun G m u v w => map_injective s s.injective ((spanning_set_iff_vanishing.1 h _ m (u.map s) v ?_).trans
    (map_zero _).symm), fun h => spanning_set_iff_vanishing.2 fun H m u v w => MvPolynomial.ext _ _ fun μ => by_contra fun n => ?_⟩
  · rintro _ ⟨x, y, rfl⟩
    rw [eval_map_ring_hom_height_chain_conjectures, w x y, map_zero]
  · obtain ⟨φ, Φ, a, -, b⟩ := transfer_to_smaller_field (σ := Fin (N + 1)) s n
    rw [← (b H).1, spanning_set_iff_vanishing.1 h _ m ((b H).2.1 m u) v fun x y => by rw [(b H).2.2, w _ ⟨x, y, rfl⟩, map_zero]] at a
    exact a rfl
theorem exists_nonvanishing_homogeneous.map (s : K →+* L) {p : finsupp_zmod_p K N → Prop} (h : exists_nonvanishing_homogeneous k X p) : exists_nonvanishing_homogeneous k ((s ∘ ·) '' X) fun y => ∃ x ∈ X, p x ∧ s ∘ x = y := by
  obtain ⟨G, m, n, u, v, w⟩ := h
  refine ⟨_, m, (map_ne_zero_iff _ (map_injective s s.injective)).2 n, u.map s, v, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  exact ⟨x, y, w x y fun a => z (by rw [eval_map_ring_hom_height_chain_conjectures, a, map_zero]), rfl⟩

theorem homogeneous_decomposition_in_ideal_height_chain_conjectures {σ ι : Type} [Fintype ι] {F : ι → MvPolynomial σ K} (h : ∀ i, (F i).IsHomogeneous e) {G : MvPolynomial σ K}
    (u : G.IsHomogeneous (m + e)) (v : G ∈ Ideal.span (Set.range F)) :
    ∃ q : ι → MvPolynomial σ K, (∀ i, (q i).IsHomogeneous m) ∧ ∑ i, q i * F i = G := by
  obtain ⟨p, hp⟩ := Ideal.mem_span_range_iff_exists_fun.1 v
  refine ⟨fun i => homogeneousComponent m (p i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h2 := congrArg (fun A => (E291425.grading_algebra_map A).coeff (m + e)) hp
  simp only [E291425.grading_map_homogeneous_formula u, Polynomial.coeff_C_mul_X_pow, if_true] at h2
  rw [← h2, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, E291425.grading_map_homogeneous_formula (h i), ← mul_assoc, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C, E291425.grading_map_coeff_equals_homogeneous_component]
namespace injective_polynomial_tuple
variable (f : injective_polynomial_tuple K N e)
theorem null : ∃ n, ∀ i, MvPolynomial.X i ^ n ∈ Ideal.span (Set.range f.F) := by
  have : ∀ i, MvPolynomial.X i ∈ (Ideal.span (Set.range f.F)).radical := fun i => by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
    intro y hy
    rw [aeval_X, f.lie_module_property y fun i => hy _ (Ideal.subset_span ⟨i, rfl⟩)]
    rfl
  choose n hn using this
  exact ⟨_, fun i => Ideal.pow_mem_of_pow_mem _ (hn i) (Finset.le_sup (Finset.mem_univ i))⟩
theorem implies_zero_preservation (φ : birational_change K N →+* L) (h : ∀ i, φ (f.F i) = 0) (i) : φ (MvPolynomial.X i) = 0 :=
  let ⟨n, hn⟩ := f.null
  eq_zero_of_pow_eq_zero ((map_pow φ _ n).symm.trans
    ((Ideal.span_le (I := RingHom.ker φ)).2 (by rintro _ ⟨j, rfl⟩; exact h j) (hn i)))
theorem eval_map_nonzero {x : finsupp_zmod_p K N} (h : x ≠ 0) : f.base_tag_true x ≠ 0 := fun z =>
  h (funext fun i => (eval_X i).symm.trans (f.implies_zero_preservation (eval x) (congrFun z) i))
theorem eval_pair_smul (c : K) (x : finsupp_zmod_p K N) : f.base_tag_true (c • x) = c ^ e • f.base_tag_true x := funext fun i => eval_smul_homogeneous_height_chain_conjectures (f.hom i) c x
theorem eval_bind_composition_homogeneous_system_evaluation (G : birational_change K N) (x : finsupp_zmod_p K N) : eval x (bind₁ f.F G) = eval (f.base_tag_true x) G := eval_bind_free_lattice_evaluation _ _ _
theorem bind_nonzero (e0 : 0 < e) {G : birational_change K N} (h : G ≠ 0) : bind₁ f.F G ≠ 0 := fun z => by
  let s := algebraMap K (AlgebraicClosure K)
  refine h (map_injective s s.injective (E291425.injective_polynomial_tuple.pull_map_injective ⟨fun i => MvPolynomial.map s (f.F i), e, e0,
    fun i => (f.hom i).map s, fun y a => f.lie_module_property y fun i => (eval_map _ _ _).symm.trans (a i)⟩ ?_))
  rw [map_zero, map_zero]
  exact (map_bind₁ _ _ _).symm.trans (by rw [z, map_zero])
def map (s : K →+* L) : injective_polynomial_tuple L N e := ⟨fun i => MvPolynomial.map s (f.F i), fun i => (f.hom i).map s, fun y h =>
  funext fun i => by simpa using f.implies_zero_preservation ((aeval y).toRingHom.comp (MvPolynomial.map s)) h i⟩
theorem matrix_apply_map_commute (s : K →+* L) (x : finsupp_zmod_p K N) : (f.map s).base_tag_true (s ∘ x) = s ∘ f.base_tag_true x := funext fun _ => eval_map_ring_hom_height_chain_conjectures _ _ _
def comp (g : injective_polynomial_tuple K N e') : injective_polynomial_tuple K N (e * e') := ⟨fun i => bind₁ f.F (g.F i), fun i => (g.hom i).aeval _ f.hom,
  fun y h => f.lie_module_property y (congrFun (g.lie_module_property _ fun i => (aeval_bind₁ _ _ _).symm.trans (h i)))⟩
theorem comp_eval_commutes_homogeneous_system_evaluation (g : injective_polynomial_tuple K N e') (x : finsupp_zmod_p K N) : (f.comp g).base_tag_true x = g.base_tag_true (f.base_tag_true x) := funext fun _ => eval_bind_free_lattice_evaluation _ _ _
def power_2 (K : Type) [Field K] (N m : ℕ) : injective_polynomial_tuple K N m := ⟨fun i => MvPolynomial.X i ^ m, fun i => isHomogeneous_X_pow i m,
  fun y h => funext fun i => eq_zero_of_pow_eq_zero (n := m) (by simpa only [map_pow, aeval_X] using h i)⟩
theorem power_structure_eval (x : finsupp_zmod_p K N) : (power_2 K N m).base_tag_true x = x ^ m := funext fun _ => by simp [power_2, base_tag_true]
def cross_level : ∀ n, injective_polynomial_tuple K N (e ^ n)
  | 0 => power_2 K N 1
  | n + 1 => (cross_level n).comp f
theorem iterate_morphism_eval (n : ℕ) (x : finsupp_zmod_p K N) : (f.cross_level n).base_tag_true x = f.base_tag_true^[n] x := by
  induction n with
  | zero => exact (power_structure_eval x).trans (pow_one x)
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact comp_eval_commutes_homogeneous_system_evaluation _ _ _
def linear_map_preserves_reduction (u : GL (Fin (N + 1)) K) : injective_polynomial_tuple K N 1 := ⟨fun i => ∑ j, C (u.1 i j) * MvPolynomial.X j,
  fun _ => IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun y h =>
    mulVec_injective_iff_isUnit.2 (u.isUnit.map (algebraMap K (AlgebraicClosure K)).mapMatrix)
      (funext fun i => by simpa [mulVec, dotProduct] using h i)⟩
theorem gl_to_linear_map_apply (u : GL (Fin (N + 1)) K) (x : finsupp_zmod_p K N) : (linear_map_preserves_reduction u).base_tag_true x = u.1 *ᵥ x :=
  funext fun _ => by simp [linear_map_preserves_reduction, base_tag_true, mulVec, dotProduct]
def cast_degree (h : e = e') : injective_polynomial_tuple K N e' := ⟨f.F, h ▸ f.hom, f.lie_module_property⟩
def conj (u v : GL (Fin (N + 1)) K) : injective_polynomial_tuple K N e := (((linear_map_preserves_reduction u⁻¹).comp f).comp (linear_map_preserves_reduction v)).cast_degree (by simp)
theorem conjugate_apply_x (u v : GL (Fin (N + 1)) K) (x : finsupp_zmod_p K N) : (f.conj u v).base_tag_true (u.1 *ᵥ x) = v.1 *ᵥ f.base_tag_true x :=
  (comp_eval_commutes_homogeneous_system_evaluation _ _ _).trans (by rw [comp_eval_commutes_homogeneous_system_evaluation, gl_to_linear_map_apply, gl_to_linear_map_apply, mulVec_mulVec, u.inv_mul, one_mulVec])
theorem proportional_if_cross_ratio_zero {G : Fin (N + 1) → birational_change K N} (h : ∀ i, (G i).IsHomogeneous e) (c : ∀ i j, f.F i * G j = f.F j * G i) :
    ∃ t : K, ∀ i, G i = C t * f.F i := by
  obtain ⟨n, hn⟩ := f.null
  choose q q_bracket_bound pm_identity using fun i => homogeneous_decomposition_in_ideal_height_chain_conjectures f.hom (isHomogeneous_X_pow i (n + e))
    (Ideal.pow_mem_of_pow_mem _ (hn i) (Nat.le_add_right _ _))
  have a : ∀ i j, MvPolynomial.X i ^ (n + e) * G j = (∑ l, q i l * G l) * f.F j := fun i j => by
    rw [← pm_identity, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ : ∃ j, f.F j ≠ 0 := by
    by_contra! z
    exact pow_ne_zero _ (X_ne_zero 0) ((pm_identity 0).symm.trans (by simp [z]))
  have b := IsHomogeneous.sum Finset.univ _ _ fun l _ => (q_bracket_bound 0 l).mul (h l)
  refine ⟨(∑ l, q 0 l * G l).coeff (Finsupp.single 0 (n + e)), fun i =>
    mul_left_cancel₀ (pow_ne_zero (n + e) (X_ne_zero 0)) ?_⟩
  rw [a, ← mul_assoc, mul_comm _ (C _), C_mul_X_pow_eq_monomial]
  refine congrArg (· * _) (eq_monomial_of_support_subset_singleton fun μ z => by_contra fun y => ?_)
  have d : μ.degree = n + e := by_contra fun w => mem_support_iff.1 z (b.coeff_eq_zero w)
  obtain ⟨l, le_E_j, hl⟩ : ∃ l, l ≠ 0 ∧ μ l ≠ 0 := by
    by_contra! w
    have : μ = Finsupp.single 0 (μ 0) := Finsupp.ext fun l => by
      by_cases u : l = 0
      · simp [u]
      · simp [u, w l u]
    rw [this, Finsupp.degree_single] at d
    exact y (d ▸ this)
  have w : MvPolynomial.X l ^ (n + e) * ∑ l, q 0 l * G l = MvPolynomial.X 0 ^ (n + e) * ∑ i, q l i * G i :=
    mul_right_cancel₀ hj (by rw [mul_assoc, mul_assoc, ← a, ← a, mul_left_comm])
  replace w := congrArg (·.coeff (Finsupp.single l (n + e) + μ)) w
  beta_reduce at w
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial_mul, coeff_monomial_mul', if_neg, one_mul] at w
  · exact mem_support_iff.1 z w
  · have := Finset.add_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l) (Finset.mem_univ 0) le_E_j
    rw [← Finsupp.degree_eq_sum, d] at this
    rw [Finsupp.single_le_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne le_E_j.symm]
    omega
theorem proportional_if_eval_cross_ratio_zero {G : Fin (N + 1) → birational_change K N} (h : ∀ i, (G i).IsHomogeneous e) (g : span_relation_weighted_sum_generators (2 * e) X)
    (c : ∀ x ∈ X, ∀ i j, f.base_tag_true x i * eval x (G j) = f.base_tag_true x j * eval x (G i)) : ∃ t : K, ∀ i, G i = C t * f.F i :=
  f.proportional_if_cross_ratio_zero h fun i j => sub_eq_zero.1 (spanning_set_iff_vanishing.1 g _ _ (((f.hom i).mul (h j)).sub ((f.hom j).mul (h i))) (two_mul e).ge
    fun x y => by rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 (c x y i j))
variable {f}
theorem adjugate_height_bound.comp {g : injective_polynomial_tuple K N e'} {Z : Set (finsupp_zmod_p K N)} (h : f.adjugate_height_bound X Y) (h' : g.adjugate_height_bound Y Z) : (f.comp g).adjugate_height_bound X Z := fun x a =>
  let ⟨c, c0, b⟩ := h x a
  let ⟨d, d0, b'⟩ := h' _ b
  ⟨d * c ^ e', mul_ne_zero d0 (pow_ne_zero _ c0), by rwa [comp_eval_commutes_homogeneous_system_evaluation, ← smul_smul, ← eval_pair_smul]⟩
theorem adjugate_height_bound.map (h : f.adjugate_height_bound X Y) (s : K →+* L) : (f.map s).adjugate_height_bound ((s ∘ ·) '' X) ((s ∘ ·) '' Y) := by
  rintro _ ⟨x, a, rfl⟩
  obtain ⟨c, c0, b⟩ := h x a
  exact ⟨s c, (map_ne_zero s).2 c0, _, b, by rw [matrix_apply_map_commute]; exact funext fun i => map_mul s _ _⟩
theorem adjugate_height_bound.conj (h : f.adjugate_height_bound X Y) (u v : GL (Fin (N + 1)) K) : (f.conj u v).adjugate_height_bound ((u.1 *ᵥ ·) '' X) ((v.1 *ᵥ ·) '' Y) := by
  rintro _ ⟨x, a, rfl⟩
  obtain ⟨c, c0, b⟩ := h x a
  exact ⟨c, c0, _, b, by rw [conjugate_apply_x]; exact mulVec_smul _ _ _⟩
theorem adjugate_height_bound.pull (h : f.adjugate_height_bound X Y) (e0 : 0 < e) {p : finsupp_zmod_p K N → Prop} (o : exists_nonvanishing_homogeneous k Y p) :
    exists_nonvanishing_homogeneous (e * k) X fun x => ∃ c : K, c ≠ 0 ∧ c • f.base_tag_true x ∈ Y ∧ p (c • f.base_tag_true x) :=
  let ⟨G, m, n, u, v, w⟩ := o
  ⟨_, e * m, f.bind_nonzero e0 n, u.aeval _ f.hom, Nat.mul_le_mul_left _ v, fun x y z => (h x y).imp fun c a =>
    ⟨a.1, a.2, w _ a.2 (by rw [eval_smul_homogeneous_height_chain_conjectures u, ← f.eval_bind_composition_homogeneous_system_evaluation]; exact mul_ne_zero (pow_ne_zero _ a.1) z)⟩⟩
theorem adjugate_height_bound.push (h : f.adjugate_height_bound X Y) (e0 : 0 < e) (g : span_relation_weighted_sum_generators (e * k) X) : span_relation_weighted_sum_generators k Y := fun o =>
  g ((h.pull e0 o).mono le_rfl subset_rfl fun _ _ ⟨_, _, _, z⟩ => z)
theorem main_iteration_to (f : injective_polynomial_tuple L N e) (s : K →+* L) (g : span_relation_weighted_sum_generators (2 * e) X)
    (h : ∀ x ∈ X, ∃ (c : L) (y : finsupp_zmod_p K N), f.base_tag_true (s ∘ x) = c • s ∘ y) :
    ∃ (f₁ : injective_polynomial_tuple K N e) (t : L), t ≠ 0 ∧ ∀ i, MvPolynomial.map s (f₁.F i) = C t * f.F i := by
  obtain ⟨j, μ, hj⟩ : ∃ j μ, (f.F j).coeff μ ≠ 0 := by
    by_contra! z
    exact f.eval_map_nonzero one_ne_zero (funext fun i => (congrArg _ (MvPolynomial.ext _ 0 (z i))).trans (map_zero _))
  obtain ⟨φ, Φ, a, b, d⟩ := transfer_to_smaller_field (σ := Fin (N + 1)) s hj
  obtain ⟨t, ht⟩ := f.proportional_if_eval_cross_ratio_zero (fun i => ((d _).2.1 e (f.hom i)).map s) ((eval_gen_monomial s).2 g) (by
    rintro _ ⟨x, y, rfl⟩ i j
    obtain ⟨c, z, w⟩ := h x y
    have : ∀ i, eval (s ∘ x) (f.F i) = c * s (z i) := congrFun w
    simp only [eval_map_ring_hom_height_chain_conjectures, (d _).2.2, base_tag_true, this, b, map_mul]
    ring)
  have t0 : t ≠ 0 := fun z => a (by simpa [z, coeff_map, (d _).1] using congrArg (·.coeff μ) (ht j))
  refine ⟨⟨_, fun i => (d _).2.1 e (f.hom i), fun y w => funext fun i => ?_⟩, t, t0, ht⟩
  let _ := ((algebraMap L (AlgebraicClosure L)).comp s).toAlgebra
  let ψ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  refine (map_eq_zero ψ).1 (congrFun (f.lie_module_property (fun i => ψ (y i)) fun i => ?_) i)
  have := congrArg (aeval fun i => ψ (y i)) (ht i)
  rw [aeval_def, eval₂_map] at this
  replace this := (comp_aeval_apply y ψ _).trans this
  rw [w, map_zero, map_mul, aeval_C] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((map_ne_zero _).2 t0)
end injective_polynomial_tuple
theorem span_relation_weighted_sum_generators.linear_map_preserves_reduction (h : span_relation_weighted_sum_generators k X) (u : GL (Fin (N + 1)) K) : span_relation_weighted_sum_generators k ((u.1 *ᵥ ·) '' X) :=
  injective_polynomial_tuple.adjugate_height_bound.push (f := injective_polynomial_tuple.linear_map_preserves_reduction u) (fun x a => ⟨1, one_ne_zero, x, a, by rw [one_smul, injective_polynomial_tuple.gl_to_linear_map_apply]⟩) one_pos
    (by rwa [one_mul])

def Frame (X : Set (finsupp_zmod_p K N)) : Prop := (1 : finsupp_zmod_p K N) ∈ X ∧ ∀ i, ∃ c : K, c ≠ 0 ∧ Pi.single i c ∈ X
theorem exists_gl_transform_to_frame (h : span_relation_weighted_sum_generators (N + 1) X) : ∃ u : GL (Fin (N + 1)) K, Frame ((u.1 *ᵥ ·) '' X) := by
  have sp : Submodule.span K X = ⊤ := by
    by_contra n
    obtain ⟨φ, a, b⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have c : ∀ x, eval x (∑ j, C (φ (Pi.single j 1)) * MvPolynomial.X j) = φ x := fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      simp [mul_comm]
    refine a (LinearMap.ext fun x => ?_)
    rw [← c, spanning_set_iff_vanishing.1 h _ 1 (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _) (by omega)
      fun x y => (c x).trans (b (Submodule.subset_span y)), map_zero]
    rfl
  have := Submodule.exists_fun_fin_finrank_span_eq K X
  rw [sp, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨x, x1, -, C0prime_lower_bound⟩ := this
  obtain ⟨P, hP⟩ := (linearIndependent_cols_iff_isUnit (A := (of x)ᵀ)).1 C0prime_lower_bound
  obtain ⟨_, ⟨z, derivation_pair_in_closure, rfl⟩, total_scale⟩ := (h.linear_map_preserves_reduction P⁻¹).ex (p := fun y => ∀ i, y i ≠ 0) ⟨∏ i, MvPolynomial.X i, _,
    Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i, IsHomogeneous.prod _ _ (fun _ => 1) fun i _ => isHomogeneous_X _ i,
    by simp, fun y _ a => by simpa [Finset.prod_eq_zero_iff] using a⟩
  obtain ⟨D, hD⟩ := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (inv_ne_zero (total_scale i)).isUnit)
  refine ⟨D * P⁻¹, ⟨z, derivation_pair_in_closure, funext fun i => ?_⟩, fun i => ⟨_, inv_ne_zero (total_scale i), x i, x1 i, ?_⟩⟩
  · rw [Units.val_mul, hD]
    beta_reduce
    rw [← mulVec_mulVec, mulVec_diagonal]
    exact inv_mul_cancel₀ (total_scale i)
  · beta_reduce
    rw [show x i = P.1 *ᵥ Pi.single i 1 by rw [hP, mulVec_single_one]; rfl, mulVec_mulVec, Units.val_mul, mul_assoc,
      P.inv_mul, mul_one, hD, diagonal_mulVec_single, mul_one]
theorem Frame.frame_scalar_matrix_proportionality (h : Frame X) (s s' : K →+* L) {A : Matrix (Fin (N + 1)) (Fin (N + 1)) L}
    (a : ∀ x ∈ X, ∃ c : L, A *ᵥ (s ∘ x) = c • s' ∘ x) : ∃ t : L, A = t • 1 := by
  have d : ∀ i j, j ≠ i → A i j = 0 := fun i j n => by
    obtain ⟨c, c0, b⟩ := h.2 j
    obtain ⟨t, w⟩ := a _ b
    simpa [mulVec, dotProduct, Pi.single_apply, apply_ite s, n.symm, c0] using congrFun w i
  obtain ⟨t, w⟩ := a _ h.1
  refine ⟨t, Matrix.ext fun i j => ?_⟩
  by_cases n : j = i
  · simpa [mulVec, dotProduct, n, Fintype.sum_eq_single i (d i)] using congrFun w i
  · simp [d i j n, Ne.symm n]

end height_chain_conjectures
