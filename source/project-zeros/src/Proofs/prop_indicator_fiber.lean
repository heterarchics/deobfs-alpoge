module

public import Proofs.exponential_monotone_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

open Classical in
def Z_F_family (p : Prop) : ℚ := if p then 1 else 0

theorem indicator_true_eq_one_indexed_norm_entropy_fiber {p : Prop} (h : p) : Z_F_family p = 1 := by simp [Z_F_family, h]
theorem indicator_false_eq_zero_indexed_norm_entropy_fiber {p : Prop} (h : ¬p) : Z_F_family p = 0 := by simp [Z_F_family, h]
theorem indicator_nonzero_iff {p : Prop} : Z_F_family p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [Z_F_family, h]
theorem indicator_mul_rational {p : Prop} {_ : Decidable p} (c : ℚ) :
    (if p then c else 0) = Z_F_family p * c := by
  by_cases h : p <;> simp [Z_F_family, h]
theorem indicator_conjunction_multiplicative (p q : Prop) : Z_F_family (p ∧ q) = Z_F_family p * Z_F_family q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [Z_F_family, hp, hq]
theorem indicator_universal_product {J : Type} [Fintype J] (p : J → Prop) : Z_F_family (∀ j, p j) = ∏ j, Z_F_family (p j) := by
  by_cases h : ∀ j, p j
  · simp [indicator_true_eq_one_indexed_norm_entropy_fiber h, indicator_true_eq_one_indexed_norm_entropy_fiber (h _)]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [indicator_false_eq_zero_indexed_norm_entropy_fiber h, Finset.prod_eq_zero (mem_univ j) (indicator_false_eq_zero_indexed_norm_entropy_fiber hj)]
theorem sum_indicator_singleton_right {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, Z_F_family (j = a) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [indicator_false_eq_zero_indexed_norm_entropy_fiber hj, zero_mul]) (by simp),
    indicator_true_eq_one_indexed_norm_entropy_fiber rfl, one_mul]
theorem sum_indicator_singleton_left {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, Z_F_family (a = j) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [indicator_false_eq_zero_indexed_norm_entropy_fiber (Ne.symm hj), zero_mul]) (by simp),
    indicator_true_eq_one_indexed_norm_entropy_fiber rfl, one_mul]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → euclidean_plane} {y' : V' → euclidean_plane}

def kernel_well_defined_on_fibers_weight_system_pairing (y : V → euclidean_plane) (y' : V' → euclidean_plane) (z : euclidean_plane) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) →
    K x₁ x₁' = K x₂ x₂'

def kernel_submonoid (X : V → Type) (X' : V' → Type) (y : V → euclidean_plane) (y' : V' → euclidean_plane) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, kernel_well_defined_on_fibers_weight_system_pairing y y' z K}

theorem kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C {z : euclidean_plane} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : kernel_well_defined_on_fibers_weight_system_pairing y y' z K) :
    K ∈ kernel_submonoid X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem kernel_closed_under_multiplication {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ kernel_submonoid X X' y y')
    (h' : K' ∈ kernel_submonoid X X' y y') : (fun x x' => K x x' * K' x x') ∈ kernel_submonoid X X' y y' :=
  Submonoid.mul_mem _ h h'

theorem kernel_closed_under_finite_product {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ kernel_submonoid X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ kernel_submonoid X X' y y' := by
  rw [show (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j by funext; simp [Finset.prod_apply]]
  exact Submonoid.prod_mem _ h

theorem constant_mem_kernel_submonoid (c : ℚ) : (fun _ _ => c) ∈ kernel_submonoid X X' y y' :=
  kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C (z := 0) fun _ _ _ _ _ _ => rfl

theorem kernel_contains_indicator_of_intersection {J : Type} [Finite J] (z : J → euclidean_plane) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, kernel_well_defined_on_fibers_weight_system_pairing y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => Z_F_family (P x x')) ∈ kernel_submonoid X X' y y' := by
  have := Fintype.ofFinite J
  rw [show (fun x x' => Z_F_family (P x x')) = fun x x' => ∏ j ∈ univ, Z_F_family (R j x x') by
    funext x x'; rw [← indicator_universal_product, hP]]
  exact kernel_closed_under_finite_product _ fun j _ =>
    kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C fun x₁ x₂ x₁' x₂' h₁ h₂ => congrArg Z_F_family (h j x₁ x₂ x₁' x₂' h₁ h₂)

theorem kernel_pullback {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ kernel_submonoid X X' y y')
    {w : W → euclidean_plane} {w' : W' → euclidean_plane}
    (σ : euclidean_plane → euclidean_plane) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ kernel_submonoid Y Y' w w' := by
  unfold kernel_submonoid at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C (z := σ z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _
      (fun v boolean_component_weight => hφ v x₁ x₂ fun u hu => h₁ u (by rw [hu, boolean_component_weight]))
      (fun v boolean_component_weight => hφ' v x₁' x₂' fun u hu => h₂ u (by rw [hu, boolean_component_weight]))
  | one => exact constant_mem_kernel_submonoid 1
  | mul K K' _ _ ih ih' => exact kernel_closed_under_multiplication ih ih'

theorem kernel_swap {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ kernel_submonoid X X' y y') :
    (fun x' x => K x x') ∈ kernel_submonoid X' X y' y := by
  unfold kernel_submonoid at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C (z := z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact constant_mem_kernel_submonoid 1
  | mul K K' _ _ ih ih' => exact kernel_closed_under_multiplication ih ih'

theorem kernel_local_factorization {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ kernel_submonoid X X' y y')
    (Z : Finset euclidean_plane) {z₀ : euclidean_plane} (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : euclidean_plane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, kernel_well_defined_on_fibers_weight_system_pairing y y' z (A z)) ∧
      ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  unfold kernel_submonoid at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    obtain ⟨z₁, hz₁, hK⟩ : ∃ z₁ ∈ Z, kernel_well_defined_on_fibers_weight_system_pairing y y' z₁ K := by
      by_cases h_z_eq : z ∈ Z
      · exact ⟨z, h_z_eq, hz⟩
      · exact ⟨z₀, h₀, fun _ _ _ _ _ _ => hz _ _ _ _ (fun v boolean_component_weight => absurd (boolean_component_weight ▸ hy v) h_z_eq)
          fun v boolean_component_weight => absurd (boolean_component_weight ▸ hy' v) h_z_eq⟩
    refine ⟨fun z x x' => if z = z₁ then K x x' else 1, fun z => ?_, fun x x' => ?_⟩
    · by_cases e : z = z₁
      · subst e
        exact fun x₁ x₂ x₁' x₂' h₁ h₂ => by simpa using hK _ _ _ _ h₁ h₂
      · exact fun _ _ _ _ _ _ => by simp [e]
    · simp [Finset.prod_ite_eq', hz₁]
  | one => exact ⟨fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ ih ih' =>
    obtain ⟨A, hA, hK⟩ := ih
    obtain ⟨A', hA', hK'⟩ := ih'
    refine ⟨fun z x x' => A z x x' * A' z x x', fun z x₁ x₂ x₁' x₂' h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp [hK, hK', Finset.prod_mul_distrib]

theorem kernel_characterization_finite [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ kernel_submonoid X X' y y' ↔ ∃ S : pairing_structure ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    set definable_by_bounded_degree_polynomials : Finset euclidean_plane := insert 0 (univ.image y ∪ univ.image y')
    obtain ⟨A, hA, hK⟩ := kernel_local_factorization h definable_by_bounded_degree_polynomials (mem_insert_self _ _) (fun v => by simp [definable_by_bounded_degree_polynomials])
      (fun v => by simp [definable_by_bounded_degree_polynomials])
    refine ⟨pairing_structure.mk {z // z ∈ definable_by_bounded_degree_polynomials} Subtype.val (fun v => ⟨y v, by simp [definable_by_bounded_degree_polynomials]⟩)
      (fun v => ⟨y' v, by simp [definable_by_bounded_degree_polynomials]⟩) (fun _ => rfl) (fun _ => rfl) (fun z => A z.1)
      (fun z x₁ x₂ x₁' x₂' h₁ h₂ => hA z.1 _ _ _ _ (fun v boolean_component_weight => h₁ v (Subtype.ext boolean_component_weight))
        (fun v boolean_component_weight => h₂ v (Subtype.ext boolean_component_weight))), fun x x' => ?_⟩
    rw [hK x x', ← Finset.prod_coe_sort]
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z ∈ univ, S.A z x x' from funext₂ hS]
    exact kernel_closed_under_finite_product _ fun z _ => kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C (z := S.place z) fun x₁ x₂ x₁' x₂' h₁ h₂ =>
      S.loc z _ _ _ _ (fun v boolean_component_weight => h₁ v ((S.hp v).trans (congrArg S.place boolean_component_weight)))
        (fun v boolean_component_weight => h₂ v ((S.hp' v).trans (congrArg S.place boolean_component_weight)))

theorem kernel_transfer_property [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type}
    (T : A → (∀ v, X v) → ℚ) (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : pairing_structure ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ kernel_submonoid X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨fun x x' => ∏ z, S.A z x x', kernel_characterization_finite.2 ⟨S, fun _ _ => rfl⟩, hT,
      fun ω x x' h0 hK => hw ω x x' h0 fun z => Finset.prod_ne_zero_iff.1 hK z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := kernel_characterization_finite.1 hK
    refine ⟨S, fun ω x => by rw [hT]; simp only [hS], fun ω x x' h0 hA => hw ω x x' h0 ?_⟩
    rw [hS]
    exact Finset.prod_ne_zero_iff.2 fun z _ => hA z

end kernels

theorem flat_instance_indexed_norm_entropy_fiber.kernel_implies_morphism {a b : flat_instance_indexed_norm_entropy_fiber} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ}
    (hK : K ∈ kernel_submonoid a.X b.X a.y b.y) (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.step_integral x ≤ b.step_integral x') : a.field_lifting_and_implicit_function b := by
  obtain ⟨S, hS, hw'⟩ := (kernel_transfer_property (A := Unit) (fun _ => a.T) (fun _ => b.T)
    fun x x' => a.step_integral x ≤ b.step_integral x').2 ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, hS (), hw' ()⟩

theorem flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.equiv_nonzero_T {a b : flat_instance_indexed_norm_entropy_fiber} (h : a.structure_dominance_transitive_closure b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  change Relation.ReflTransGen flat_instance_indexed_norm_entropy_fiber.field_lifting_and_implicit_function a b at h
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hS, -⟩ := hs
    intro hc
    apply ih
    funext x
    simp [hS x, hc]

theorem flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent (F : Flat) (G : ℝ) {a b : flat_instance_indexed_norm_entropy_fiber} (h : a.structure_dominance_transitive_closure b) (h' : b.structure_dominance_transitive_closure a) :
    a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := by_contra fun hb => h'.equiv_nonzero_T hb h0
    simp [flat_instance_indexed_norm_entropy_fiber.ex, h0, hb]
  · have hb := h.equiv_nonzero_T h0
    simp [flat_instance_indexed_norm_entropy_fiber.ex, h0, hb, le_antisymm (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_entropy_le F h h0) (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_entropy_le F h' hb)]

theorem refl_trans_gen_pointwise_lift {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop}
    (hr : ∀ p a, r p a a) {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p))
      a (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | @insert p s hp ih =>
    rw [Finset.piecewise_insert]
    refine ih.trans ?_
    have hc : s.piecewise b a p = a p := Finset.piecewise_eq_of_notMem _ _ _ hp
    have key : ∀ t, Relation.ReflTransGen (r p) (a p) t → Relation.ReflTransGen
        (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) (s.piecewise b a)
        (Function.update (s.piecewise b a) p t) := by
      intro t ht
      induction ht with
      | refl => rw [← hc, Function.update_eq_self]
      | tail _ hst ih =>
        refine ih.tail fun q => ?_
        by_cases hq : q = p
        · subst hq; simpa using hst
        · simpa [Function.update_of_ne hq] using hr q _
    exact key _ (h p)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
