import Mathlib

noncomputable section
open MvPolynomial Set

namespace ideal_saturation_main_theorems.uniform_lifting_and_separation
variable {E σ J P : Type} [Field E]

variable (E) in
def set_indicator_representation (p : ∀ (A : Type) [CommRing A], (A →+* E) → Prop) : Prop :=
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E), Function.Injective ι → T ⊆ range ι → p A ι
variable {p q : ∀ (A : Type) [CommRing A], (A →+* E) → Prop}
theorem set_indicator_representation.mono (h : set_indicator_representation E p) (i : ∀ (A : Type) [CommRing A] (ι : A →+* E), Function.Injective ι → p A ι → q A ι) : set_indicator_representation E q :=
  h.imp fun _ a => ⟨a.1, fun A _ ι j s => i A ι j (a.2 A ι j s)⟩
theorem set_indicator_representation.holds_for_and (h : set_indicator_representation E p) (h' : set_indicator_representation E q) : set_indicator_representation E fun A _ ι => p A ι ∧ q A ι := by
  obtain ⟨T, f, a⟩ := h
  obtain ⟨T', f', a'⟩ := h'
  exact ⟨_, f.union f', fun A _ ι j s => ⟨a A ι j (subset_union_left.trans s), a' A ι j (subset_union_right.trans s)⟩⟩
theorem set_indicator_representation.all [Finite P] {r : P → ∀ (A : Type) [CommRing A], (A →+* E) → Prop} (h : ∀ i, set_indicator_representation E (r i)) : set_indicator_representation E fun A _ ι => ∀ i, r i A ι := by
  choose T f a using h
  exact ⟨_, finite_iUnion f, fun A _ ι j s i => a i A ι j ((subset_iUnion T i).trans s)⟩
theorem lift [Finite P] (f : P → MvPolynomial σ E) : set_indicator_representation E fun A _ ι => ∃ g : P → MvPolynomial σ A, ∀ i, map ι (g i) = f i := by
  refine (set_indicator_representation.all (r := fun i A _ ι => ∃ g : MvPolynomial σ A, map ι g = f i) fun i =>
    ⟨_, (f i).support.finite_toSet.image (f i).coeff, fun A _ ι _ s => ?_⟩).mono fun A _ ι _ h => Classical.skolem.1 h
  choose! c hc using fun α (m : α ∈ (f i).support) => s ⟨α, m, rfl⟩
  refine ⟨∑ α ∈ (f i).support, monomial α (c α), ?_⟩
  rw [map_sum]
  conv_rhs => rw [(f i).as_sum]
  exact Finset.sum_congr rfl fun α m => by rw [map_monomial, hc α m]
theorem lift_to_QD [Fintype J] {F₀ : J → MvPolynomial σ E} {f₀ : MvPolynomial σ E} (h : f₀ ∈ Ideal.span (range F₀)) :
    set_indicator_representation E fun A _ ι => ∀ (F : J → MvPolynomial σ A) f, (∀ j, map ι (F j) = F₀ j) → map ι f = f₀ → f ∈ Ideal.span (range F) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine (lift c).mono fun A _ ι j ⟨g, hg⟩ F f e e' => Ideal.mem_span_range_iff_exists_fun.2 ⟨g, map_injective ι j ?_⟩
  simp only [map_sum, map_mul, hg, e, e', hc]

def vanishing_on_common_zero_set {A : Type} [CommRing A] (F : J → MvPolynomial σ A) (f : MvPolynomial σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : σ → k), (x ≠ 0 ∧ ∀ j, eval₂ φ x (F j) = 0) → eval₂ φ x f = 0
def degree_embedding {A : Type} [CommRing A] (F : J → MvPolynomial σ A) (H : P → MvPolynomial σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : σ → k), (x ≠ 0 ∧ ∀ j, eval₂ φ x (F j) = 0) → ∃ i, eval₂ φ x (H i) ≠ 0
theorem zero_2 {A k : Type} [CommRing A] [Field k] {φ : A →+* k} {x : σ → k} {s : Set (MvPolynomial σ A)} (h : ∀ g ∈ s, eval₂ φ x g = 0) :
    ∀ f ∈ Ideal.span s, eval₂ φ x f = 0 := (Ideal.span_le (s := s) (I := RingHom.ker (eval₂Hom φ x))).2 h
theorem fin [Finite σ] {F : J → MvPolynomial σ E} {H : P → MvPolynomial σ E} (h : degree_embedding F H) : ∃ (m : ℕ) (t : Fin m → P), degree_embedding F (H ∘ t) := by
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range H)).1 (IsNoetherian.noetherian (Ideal.span (range H)))
  choose t ht using fun a : s => s1 a.2
  refine ⟨_, t ∘ s.equivFin.symm, fun k _ φ x o => by_contra fun n => ?_⟩
  obtain ⟨i, hi⟩ := h k φ x o
  refine hi (zero_2 (s := s) (fun g m => by_contra fun z => n ⟨s.equivFin ⟨g, m⟩, ?_⟩) _ (s2.le (Submodule.subset_span ⟨i, rfl⟩)))
  simpa [ht] using z

variable [Finite σ] (rational_theta_series : ∀ (J : Type) [Fintype J] (F : J → MvPolynomial σ E) f, vanishing_on_common_zero_set F f → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ Ideal.span (range F))
include rational_theta_series
theorem vanishing_lifting [Fintype J] {F₀ : J → MvPolynomial σ E} {f₀ : MvPolynomial σ E} (h : vanishing_on_common_zero_set F₀ f₀) :
    set_indicator_representation E fun A _ ι => ∀ (F : J → MvPolynomial σ A) f, (∀ j, map ι (F j) = F₀ j) → map ι f = f₀ → vanishing_on_common_zero_set F f := by
  choose e he using rational_theta_series J F₀ f₀ h
  refine (set_indicator_representation.all fun l => lift_to_QD (he l)).mono fun A _ ι _ a F f c c' k _ φ x o => ?_
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  have := zero_2 (forall_mem_range.2 o.2) _ (a l F ((X l * f) ^ e l) c (by rw [map_pow, map_mul, map_X, c']))
  rw [eval₂_pow, eval₂_mul, eval₂_X] at this
  exact (mul_eq_zero.1 (eq_zero_of_pow_eq_zero this)).resolve_left hl
theorem nz [Fintype J] [Fintype P] {F₀ : J → MvPolynomial σ E} {H₀ : P → MvPolynomial σ E} (h : degree_embedding F₀ H₀) :
    set_indicator_representation E fun A _ ι => ∀ (F : J → MvPolynomial σ A) (H : P → MvPolynomial σ A), (∀ j, map ι (F j) = F₀ j) → (∀ i, map ι (H i) = H₀ i) → degree_embedding F H := by
  refine (vanishing_lifting rational_theta_series (F₀ := Sum.elim F₀ H₀) (f₀ := 1) fun k _ φ x o => ?_).mono fun A _ ι _ a F H c c' k _ φ x o => by_contra fun n => ?_
  · obtain ⟨i, hi⟩ := h k φ x ⟨o.1, fun j => o.2 (.inl j)⟩
    exact absurd (o.2 (.inr i)) hi
  · have := a (Sum.elim F H) 1 (Sum.rec c c') (map_one _) k φ x ⟨o.1, Sum.rec o.2 fun i => by_contra fun z => n ⟨i, z⟩⟩
    simp at this

end ideal_saturation_main_theorems.uniform_lifting_and_separation
