module

public import Proofs.flat_energy_exponential

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

open Classical in
def finset_sum_zf (p : Prop) : ℚ := if p then 1 else 0

theorem prop_indicator_true {p : Prop} (h : p) : finset_sum_zf p = 1 := ite_eq_left h
theorem prop_indicator_false {p : Prop} (h : ¬p) : finset_sum_zf p = 0 := ite_eq_right h
theorem prop_indicator_ne_zero_iff {p : Prop} : finset_sum_zf p ≠ 0 ↔ p := by simp [finset_sum_zf]
theorem prop_indicator_mul_c {p : Prop} {_ : Decidable p} (c : ℚ) : (if p then c else 0) = finset_sum_zf p * c := by
  by_cases h : p <;> simp [finset_sum_zf, h]
theorem prop_indicator_and_mul (p q : Prop) : finset_sum_zf (p ∧ q) = finset_sum_zf p * finset_sum_zf q := by
  by_cases h : p <;> by_cases h' : q <;> simp [finset_sum_zf, h, h']
theorem prop_indicator_forall_prod {J : Type} [Fintype J] (p : J → Prop) : finset_sum_zf (∀ j, p j) = ∏ j, finset_sum_zf (p j) := by
  classical
  simp only [finset_sum_zf, Fintype.prod_boole]
  congr
theorem sum_indicator_eq_at_indexed_norm_entropy_fiber {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, finset_sum_zf (j = a) * f j = f a := by
  classical
  simp [finset_sum_zf]
theorem sum_indicator_eq_at_symm_indexed_norm_entropy_fiber {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, finset_sum_zf (a = j) * f j = f a := by
  classical
  simp [finset_sum_zf]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → euclidean_plane} {y' : V' → euclidean_plane}

def kernel_well_defined_on_fiber (y : V → euclidean_plane) (y' : V' → euclidean_plane) (z : euclidean_plane) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'

def kernel_submonoid (X : V → Type) (X' : V' → Type) (y : V → euclidean_plane) (y' : V' → euclidean_plane) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, kernel_well_defined_on_fiber y y' z K}

theorem kernel_well_defined_on_fiber.mem_2 {z : euclidean_plane} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : kernel_well_defined_on_fiber y y' z K) : K ∈ kernel_submonoid X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem kernel_submonoid_mul_closed {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ kernel_submonoid X X' y y') (h' : K' ∈ kernel_submonoid X X' y y') :
    (fun x x' => K x x' * K' x x') ∈ kernel_submonoid X X' y y' := mul_mem h h'

theorem kernel_submonoid_finprod_closed {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ kernel_submonoid X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ kernel_submonoid X X' y y' := by
  have e : (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h

theorem constant_mem_kernel_submonoid (c : ℚ) : (fun _ _ => c) ∈ kernel_submonoid X X' y y' :=
  kernel_well_defined_on_fiber.mem_2 (z := 0) fun _ _ _ _ _ _ => rfl

theorem conjunctive_kernel_mem {J : Type} [Finite J] (z : J → euclidean_plane) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, kernel_well_defined_on_fiber y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => finset_sum_zf (P x x')) ∈ kernel_submonoid X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, prop_indicator_forall_prod]
  exact kernel_submonoid_finprod_closed _ fun j _ => kernel_well_defined_on_fiber.mem_2 (z := z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]

theorem kernel_submonoid_pullback {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ kernel_submonoid X X' y y') {w : W → euclidean_plane} {w' : W' → euclidean_plane}
    (σ : euclidean_plane → euclidean_plane) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ kernel_submonoid Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact kernel_well_defined_on_fiber.mem_2 (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v boolean_component_weight => hφ v _ _ (boolean_component_weight ▸ h₁)) fun v boolean_component_weight => hφ' v _ _ (boolean_component_weight ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact kernel_submonoid_mul_closed h h'

theorem kernel_submonoid_symm {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ kernel_submonoid X X' y y') :
    (fun x' x => K x x') ∈ kernel_submonoid X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact kernel_well_defined_on_fiber.mem_2 (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact kernel_submonoid_mul_closed h h'

theorem kernel_submonoid_factorization {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ kernel_submonoid X X' y y') (Z : Finset euclidean_plane) {z₀ : euclidean_plane}
    (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : euclidean_plane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, kernel_well_defined_on_fiber y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single : ∀ K : (∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, kernel_well_defined_on_fiber y y' z K →
      ∃ A : euclidean_plane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, kernel_well_defined_on_fiber y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases morphism_evaluation_at_points : z ∈ Z
    · exact single K z morphism_evaluation_at_points hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v boolean_component_weight => absurd (boolean_component_weight ▸ hy v) morphism_evaluation_at_points) fun v boolean_component_weight => absurd (boolean_component_weight ▸ hy' v) morphism_evaluation_at_points
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A * A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]

theorem kernel_submonoid_finite_char [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ kernel_submonoid X X' y y' ↔ ∃ S : local_coupling ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := kernel_submonoid_factorization h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y') : Finset euclidean_plane), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v boolean_component_weight => h₁ v (Subtype.ext boolean_component_weight))
                fun v boolean_component_weight => h₂ v (Subtype.ext boolean_component_weight) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact kernel_submonoid_finprod_closed _ fun z _ => kernel_well_defined_on_fiber.mem_2 (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v boolean_component_weight => h₁ v (boolean_component_weight ▸ S.hp v)) fun v boolean_component_weight => h₂ v (boolean_component_weight ▸ S.hp' v)

theorem kernel_submonoid_transfer_equiv [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type} (T : A → (∀ v, X v) → ℚ)
    (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : local_coupling ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ kernel_submonoid X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, kernel_submonoid_finite_char.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := kernel_submonoid_finite_char.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩

end kernels

theorem flat_instance_indexed_norm_entropy_fiber.kernel_induced_morphism {a b : flat_instance_indexed_norm_entropy_fiber} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ} (hK : K ∈ kernel_submonoid a.X b.X a.y b.y)
    (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x') (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.step_integral x ≤ b.step_integral x') :
    a.field_lifting_and_implicit_function b := by
  obtain ⟨S, h, h'⟩ := (kernel_submonoid_transfer_equiv (fun _ : Unit => a.T) (fun _ => b.T) fun x x' => a.step_integral x ≤ b.step_integral x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩

theorem flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ne_zero_of_equiv {a b : flat_instance_indexed_norm_entropy_fiber} (h : a.structure_dominance_transitive_closure b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])

theorem flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant (F : Flat) (G : ℝ) {a b : flat_instance_indexed_norm_entropy_fiber} (h : a.structure_dominance_transitive_closure b) (h' : b.structure_dominance_transitive_closure a) : a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := not_not.1 fun hb => h'.ne_zero_of_equiv hb h0
    simp only [flat_instance_indexed_norm_entropy_fiber.ex, h0, hb, ite_true]
  · have hb := h.ne_zero_of_equiv h0
    simp only [flat_instance_indexed_norm_entropy_fiber.ex, h0, hb, ite_false, le_antisymm (h.counting_at_N_bound F h0) (h'.counting_at_N_bound F hb)]

theorem reflexive_trans_gen_pointwise {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop} (hr : ∀ p a, r p a a)
    {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e : s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
