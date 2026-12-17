module

public import Proofs.polynomial_interpolation_coloring

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
variable {P V V' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def kernel_well_defined_on_fiber (y' : V' → P) (y : V → P) (p : P) (k : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∀ a a' b b', (∀ v, y' v = p → a v = a' v) → (∀ v, y v = p → b v = b' v) → k a b = k a' b'

def Loc (y' : V' → P) (y : V → P) (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), (∀ p, kernel_well_defined_on_fiber y' y p (k p)) ∧
    ∀ a b, K a b = ∏ p ∈ s, k p a b

def kernel_apply_x [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (K : (∀ v, X' v) → (∀ v, X v) → ℚ)
    (T : (∀ v, X v) → ℚ) (a : ∀ v, X' v) : ℚ :=
  ∑ b, K a b * T b

section closure
variable {y' : V' → P} {y : V → P} {K K' : (∀ v, X' v) → (∀ v, X v) → ℚ}

theorem Loc.multiset_nil : Loc y' y (fun (_ : ∀ v, X' v) (_ : ∀ v, X v) => (1 : ℚ)) :=
  ⟨∅, fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩

theorem kernel_well_defined_on_fiber.implies_loc {p : P} (h : kernel_well_defined_on_fiber y' y p K) : Loc y' y K := by
  classical
  refine ⟨{p}, fun q => if q = p then K else fun _ _ => 1, fun q a a' b b' ha hb => ?_, fun a b => by simp⟩
  by_cases hq : q = p
  · subst hq; simpa using h a a' b b' ha hb
  · simp [hq]

theorem Loc.loc_factorization_weight_system_pairing_2 (h : Loc y' y K) (t : Finset P) :
    ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), t ⊆ s ∧ (∀ p, kernel_well_defined_on_fiber y' y p (k p)) ∧
      ∀ u, s ⊆ u → ∀ a b, K a b = ∏ p ∈ u, k p a b := by
  classical
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨t ∪ s, fun p => if p ∈ s then k p else fun _ _ => 1, subset_union_left, fun p a a' b b' ha hb => ?_,
    fun u hu a b => ?_⟩
  · by_cases hp : p ∈ s
    · simpa [hp] using hk p a a' b b' ha hb
    · simp [hp]
  · rw [hK, ← prod_subset (subset_union_right.trans hu) (fun p _ hp => by simp [hp])]
    exact prod_congr rfl fun p hp => by simp [hp]

theorem Loc.mul (h : Loc y' y K) (h' : Loc y' y K') : Loc y' y fun a b => K a b * K' a b := by
  classical
  obtain ⟨s, k, -, hk, hK⟩ := h.loc_factorization_weight_system_pairing_2 ∅
  obtain ⟨s', k', hs, hk', hK'⟩ := h'.loc_factorization_weight_system_pairing_2 s
  refine ⟨s', fun p a b => k p a b * k' p a b, fun p a a' b b' ha hb => ?_, fun a b => ?_⟩
  · simp only [hk p a a' b b' ha hb, hk' p a a' b b' ha hb]
  · simp only [hK s' hs, hK' s' subset_rfl, prod_mul_distrib]

theorem Loc.finset_prod_x {ι : Type} (t : Finset ι) {L : ι → (∀ v, X' v) → (∀ v, X v) → ℚ} (h : ∀ i ∈ t, Loc y' y (L i)) :
    Loc y' y fun a b => ∏ i ∈ t, L i a b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Loc.multiset_nil
  | insert i t hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Loc.congr (h : Loc y' y K) (e : ∀ a b, K' a b = K a b) : Loc y' y K' := by
  have : K' = K := funext fun a => funext (e a)
  rwa [this]

theorem Loc.main_construction_lemma [Fintype V] {Y : V → Type} (y : V → P) (L : ∀ v, Y v → X v → ℚ) :
    Loc y y fun (a : ∀ v, Y v) (b : ∀ v, X v) => ∏ v, L v (a v) (b v) :=
  Loc.finset_prod_x _ fun v _ => kernel_well_defined_on_fiber.implies_loc (p := y v) fun a a' b b' ha hb => by simp only [ha v rfl, hb v rfl]

def Val_valid_encoding_pair (y' : V' → P) (y : V → P) (g : (∀ v, X' v) → ∀ v, X v) : Prop :=
  ∀ v a a', (∀ u, y' u = y v → a u = a' u) → g a v = g a' v

open Classical in
theorem Loc.subst [Fintype V] {g : (∀ v, X' v) → ∀ v, X v} (hg : Val_valid_encoding_pair y' y g) :
    Loc y' y fun a b => if b = g a then (1 : ℚ) else 0 := by
  refine (Loc.finset_prod_x (univ : Finset V) (L := fun v a b => if b v = g a v then (1 : ℚ) else 0) fun v _ =>
    kernel_well_defined_on_fiber.implies_loc (p := y v) fun a a' b b' ha hb => by simp only [hb v rfl, hg v a a' ha]).congr fun a b => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, funext_iff]

theorem Val_valid_encoding_pair.ultrafilter_limit_map_single {h : V → V'} (hy : ∀ v, y' (h v) = y v) (r : ∀ v, X' (h v) → X v) :
    Val_valid_encoding_pair y' y fun (a : ∀ v, X' v) v => r v (a (h v)) :=
  fun v a a' H => by simp only [H (h v) (hy v)]

theorem Loc.loc_subst_weight_system_pairing_2 {U U' : Type} {Y : U → Type} {Y' : U' → Type} {w : U → P} {w' : U' → P} (h : Loc y' y K)
    {g : (∀ u, Y u) → ∀ v, X v} {g' : (∀ u, Y' u) → ∀ v, X' v} (hg : Val_valid_encoding_pair w y g) (hg' : Val_valid_encoding_pair w' y' g') :
    Loc w' w fun a b => K (g' a) (g b) := by
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨s, fun p a b => k p (g' a) (g b), fun p a a' b b' ha hb => hk p _ _ _ _ ?_ ?_, fun a b => hK _ _⟩
  · rintro v rfl; exact hg' v a a' ha
  · rintro v rfl; exact hg v b b' hb

end closure

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

theorem kernel_apply_add (K : (∀ v, X' v) → (∀ v, X v) → ℚ) (S T : (∀ v, X v) → ℚ) :
    kernel_apply_x K (S + T) = kernel_apply_x K S + kernel_apply_x K T := by
  funext a; simp [kernel_apply_x, mul_add, sum_add_distrib]

theorem kernel_apply_zero (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : kernel_apply_x K (0 : (∀ v, X v) → ℚ) = 0 := by
  funext a; simp [kernel_apply_x]

open Classical in
theorem kernel_apply_indicator (c : (∀ v, X' v) → ℚ) (g : (∀ v, X' v) → ∀ v, X v) (T : (∀ v, X v) → ℚ) (a : ∀ v, X' v) :
    kernel_apply_x (fun a b => c a * if b = g a then (1 : ℚ) else 0) T a = c a * T (g a) := by
  simp [kernel_apply_x]

def lift_to_QD {ι : Type} [DecidableEq ι] (β : V → ι) (x₀ m : ∀ v, X v) (i : ι) (v : V) : X v :=
  if β v = i then m v else x₀ v

open Classical in
theorem sum_over_matching_functions {ι : Type} [Fintype ι] [DecidableEq ι] (β : V → ι) (x₀ : ∀ v, X v)
    (H : (ι → ∀ v, X v) → ℚ) :
    ∑ μ : ι → ∀ v, X v, (∏ i, if ∀ v, β v ≠ i → μ i v = x₀ v then (1 : ℚ) else 0) * H μ =
      ∑ m, H (lift_to_QD β x₀ m) := by
  have inj : Function.Injective (lift_to_QD β x₀) := fun m m' h => funext fun v => by
    simpa [lift_to_QD] using congrFun (congrFun h (β v)) v
  rw [← sum_image (f := H) (s := univ) (fun a _ b _ h => inj h)]
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext μ
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    refine ⟨fun v => μ (β v) v, funext fun i => funext fun v => ?_⟩
    by_cases boolean_component_weight : β v = i
    · simp [lift_to_QD, boolean_component_weight]
    · simp [lift_to_QD, boolean_component_weight, h i v boolean_component_weight]
  · rintro ⟨m, rfl⟩ i v boolean_component_weight
    simp [lift_to_QD, boolean_component_weight]

theorem Loc.comp {y'' : V'' → P} {y : V → P} {y' : V' → P} {K : (∀ v, X'' v) → (∀ v, X v) → ℚ}
    {K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : Loc y'' y K) (h' : Loc y y' K') (x₀ : ∀ v, X v) :
    Loc y'' y' fun a c => ∑ b, K a b * K' b c := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.loc_factorization_weight_system_pairing_2 (univ.image y)
  obtain ⟨u, k', hu, hk', hK'⟩ := h'.loc_factorization_weight_system_pairing_2 s
  let β : V → u := fun v => ⟨y v, hu (hs (mem_image_of_mem y (mem_univ v)))⟩
  refine ⟨u, fun p a c => ∑ m : ∀ v, X v, (if ∀ v, y v ≠ p → m v = x₀ v then 1 else 0) * (k p a m * k' p m c),
    fun p a a' c c' ha hc => sum_congr rfl fun m _ => ?_, fun a c => ?_⟩
  · rw [hk p a a' m m ha fun _ _ => rfl, hk' p m m c c' (fun _ _ => rfl) hc]
  · rw [← prod_coe_sort u, prod_univ_sum, Fintype.piFinset_univ]
    have := sum_over_matching_functions β x₀ fun μ => ∏ i : u, k i a (μ i) * k' i (μ i) c
    simp only [prod_mul_distrib] at this ⊢
    refine Eq.trans (sum_congr rfl fun m _ => ?_) (this.symm.trans (sum_congr rfl fun μ _ => ?_))
    · rw [hK u hu, hK' u subset_rfl, ← prod_coe_sort u, ← prod_coe_sort u]
      have hm : ∀ (i : u) v, y v = i → m v = lift_to_QD β x₀ m i v := fun i v boolean_component_weight => by
        rw [lift_to_QD, ite_eq_left (Subtype.ext boolean_component_weight)]
      congr 1
      · exact prod_congr rfl fun i _ => hk i _ _ _ _ (fun _ _ => rfl) (hm i)
      · exact prod_congr rfl fun i _ => hk' i _ _ _ _ (hm i) fun _ _ => rfl
    · simp only [β, Ne, Subtype.ext_iff]

theorem loc_apply_composition [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (K : (∀ v, X'' v) → (∀ v, X v) → ℚ)
    (K' : (∀ v, X v) → (∀ v, X' v) → ℚ) (T : (∀ v, X' v) → ℚ) :
    kernel_apply_x K (kernel_apply_x K' T) = kernel_apply_x (fun a c => ∑ b, K a b * K' b c) T := by
  funext a
  simp only [kernel_apply_x, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem Loc.derive_sign_function_existence [Fintype V'] {y' : V' → P} {y : V → P} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (h : Loc y' y K) (x₀ : ∀ v, X v) :
    ∃ (s : Finset P) (α : V' → s) (β : V → s) (L : s → (∀ v, X' v) → (∀ v, X v) → ℚ),
      Subtype.val ∘ α = y' ∧ Subtype.val ∘ β = y ∧ open Classical in
      ∀ T x, push α (kernel_apply_x K T) x = tensor_contraction (X := fun _ => ∀ v, X' v) (Y := fun _ => ∀ v, X v) L (push β T) x := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.loc_factorization_weight_system_pairing_2 (univ.image y ∪ univ.image y')
  let β : V → s := fun v => ⟨y v, hs (mem_union_left _ (mem_image_of_mem y (mem_univ v)))⟩
  let α : V' → s := fun v => ⟨y' v, hs (mem_union_right _ (mem_image_of_mem y' (mem_univ v)))⟩
  refine ⟨s, α, β, fun i a m => (if ∀ v, β v ≠ i → m v = x₀ v then 1 else 0) * k i a m, rfl, rfl, fun T x => ?_⟩
  have := sum_over_matching_functions β x₀ fun μ => (∏ i : s, k i (x i) (μ i)) * push β T μ
  simp only [tensor_contraction, prod_mul_distrib, mul_assoc]
  refine Eq.trans (sum_congr rfl fun m _ => ?_) this.symm
  rw [hK s subset_rfl, ← prod_coe_sort s]
  congr 1
  · refine prod_congr rfl fun i _ => hk i _ _ _ _ (fun v boolean_component_weight => ?_) fun v boolean_component_weight => ?_
    · rw [show α v = i from Subtype.ext boolean_component_weight]
    · rw [lift_to_QD, ite_eq_left (Subtype.ext boolean_component_weight)]
  · simp [push, lift_to_QD]

theorem loc_val_bound [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (F : valuation_class_entropy_decomposition_determinant_2 P) {y' : V' → P} {y : V → P}
    {K : (∀ v, X' v) → (∀ v, X v) → ℚ} (h : Loc y' y K) (T : (∀ v, X v) → ℚ) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (kernel_apply_x K T) y') ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, kernel_apply_zero, F.zero, F.zero]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := h.derive_sign_function_existence x₀
  rw [← F.push', ← F.push']
  exact F.project_x ⟨L, H T⟩ _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
