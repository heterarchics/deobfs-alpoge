import Proofs.equiv_polynomial_axioms
import Proofs.saturation_descent

set_option autoImplicit false

open MvPolynomial
open Filter hiding map

namespace ideal_saturation_main_theorems.E

namespace eventually_holds
variable {K P J : Type} [Field K] {N : ℕ} {p q : ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop}

def growth_param_conditions (p : ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop) : Prop := ∃ T : Set K, T.Finite ∧
  ∀ᶠ e in atTop, ∀ (L : Type) [Field L] (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → p L φ Z e

theorem growth_param_conditions.mono (h : growth_param_conditions p) (i : ∀ (L : Type) [Field L] φ Z e, p L φ Z e → q L φ Z e) : growth_param_conditions q :=
  h.imp fun _ a => ⟨a.1, a.2.mono fun e b L _ φ Z s => i L φ Z e (b L φ Z s)⟩

theorem growth_param_conditions.holds_for_and (h : growth_param_conditions p) (h' : growth_param_conditions q) : growth_param_conditions fun L _ φ Z e => p L φ Z e ∧ q L φ Z e := by
  obtain ⟨T, f, a⟩ := h
  obtain ⟨T', f', a'⟩ := h'
  exact ⟨_, f.union f', (a.and a').mono fun e b L _ φ Z s => ⟨b.1 L φ Z ((Set.image_mono Set.subset_union_left).trans s),
    b.2 L φ Z ((Set.image_mono Set.subset_union_right).trans s)⟩⟩

theorem growth_param_conditions.all [Finite P] {r : P → ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop} (h : ∀ i, growth_param_conditions (r i)) :
    growth_param_conditions fun L _ φ Z e => ∀ i, r i L φ Z e := by
  choose T f a using h
  exact ⟨_, Set.finite_iUnion f, (eventually_all.2 a).mono fun e b L _ φ Z s i =>
    b i L φ Z ((Set.image_mono (Set.subset_iUnion T i)).trans s)⟩

theorem zero_section_properties (f : exponential_map_posdef N K) : growth_param_conditions fun _ _ φ Z e => closure_under_ops_analytic_closure_operations Z e (map φ f) :=
  ⟨Set.range f.coeff, ((f.support.finite_toSet.image f.coeff).insert 0).subset (by
    rintro _ ⟨α, rfl⟩
    by_cases h : f.coeff α = 0
    exacts [.inl h, .inr ⟨α, mem_support_iff.2 h, rfl⟩]), (eventually_ge_atTop f.totalDegree).mono fun e h L _ φ Z s =>
      ⟨(Finset.sup_mono (support_map_subset φ f)).trans h, fun α => s ⟨_, ⟨α, rfl⟩, (coeff_map φ f α).symm⟩⟩⟩

theorem mem_2 [Fintype J] {H : J → exponential_map_posdef N K} {f : exponential_map_posdef N K} (h : f ∈ gen H) (k : ℕ) :
    growth_param_conditions fun _ _ φ Z e => k ≤ e ∧ divisibility_condition_construction_data Z e (span_2 φ H) (map φ f) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine growth_param_conditions.holds_for_and ⟨∅, Set.finite_empty, (eventually_ge_atTop k).mono fun e h _ _ _ _ _ => h⟩
    ((growth_param_conditions.all fun j => zero_section_properties (c j)).mono fun L _ φ Z e h => ⟨_, h, ?_⟩)
  simp [span_2]

theorem exp_linear_map (multi_index_sub_add_single : saturation_axioms) [Fintype J] {c : ℕ} {G : J → exponential_map_posdef N K} (h : strong_effective_nullstellensatz_c c G) (l : Fin N) :
    ∃ (h : (Fin c → J) × (Fin c → Fin N) → exponential_map_posdef N K) (k : ℕ), (∀ u j, h u * G j ∈ gen (G ∘ u.1)) ∧
      X l ^ k - ∑ u, h u * det_update_col_def G u.1 u.2 ∈ gen G := by
  classical
  let I : Ideal (exponential_map_posdef N K) :=
    { carrier := {f | ∃ h : (Fin c → J) × (Fin c → Fin N) → exponential_map_posdef N K, (∀ u j, h u * G j ∈ gen (G ∘ u.1)) ∧
        f - ∑ u, h u * det_update_col_def G u.1 u.2 ∈ gen G}
      add_mem' := fun ⟨h, a, b⟩ ⟨h', a', b'⟩ => ⟨h + h', fun u j => by simpa [add_mul] using add_mem (a u j) (a' u j), by
        simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem b b'⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := fun r f ⟨h, a, b⟩ => ⟨fun u => r * h u, fun u j => by
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (a u j), by
        simpa [mul_assoc, mul_sub, Finset.mul_sum] using Ideal.mul_mem_left _ r b⟩ }
  obtain ⟨k, h', a, b⟩ := (multi_index_sub_add_single N K I).2.2.2.2.1 1 (fun k _ φ x o => by
    obtain ⟨ι, κ, g, a, b⟩ := h k φ x ⟨o.1, fun f m => o.2 f ⟨0, by simp, by simpa using m⟩⟩
    refine (b (o.2 _ ⟨Pi.single (ι, κ) g, fun u j => ?_, ?_⟩)).elim
    · by_cases e : u = (ι, κ)
      · subst e
        simpa using a j
      · simp [Pi.single_eq_of_ne e]
    · rw [Finset.sum_eq_single (ι, κ) (fun u _ e => by simp [Pi.single_eq_of_ne e]) (by simp)]
      simp) l
  exact ⟨h', k, a, by rwa [mul_one] at b⟩

end eventually_holds
open eventually_holds

theorem main_implication : auxiliary_data_spectral_sl2_analytic → environment_bundle → finite_set_approximation_property_main_implication_chain_5 := fun o _ N n d a b K J _ _ G le ⟨_, subst_preserves_property, e', γ, can⟩ => by
  have c := (o.ideal_char_result N n a b e' K J G γ subst_preserves_property le can.1).1 can
  choose h k₁ h1 h2 using exp_linear_map o.sat subst_preserves_property
  choose k₂ h3 using (o.sat N K (gen (Sum.elim G fun u : Fin N × _ => γ u.1 u.2))).2.2.2.2.1 1 fun k _ φ x m => by
    obtain ⟨l, S, q⟩ := (c k φ x (((o.gen N K J G).1 k φ x).1.2
      ⟨m.1, fun j => m.2 _ (Ideal.subset_span ⟨.inl j, rfl⟩)⟩)).1
    exact (q (m.2 _ (Ideal.subset_span ⟨.inr (l, S), rfl⟩))).elim
  choose k₃ h4 using fun (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S' => o.radical N _ K J G subst_preserves_property
    (rel e' γ (G ∘ ι) κ μ l₁ l₂ S S') (AlgebraicClosure K) (algebraMap _ _) fun x m => (c _ _ x m).2 ι κ μ l₁ l₂ S S'
  obtain ⟨T, f, q⟩ := (growth_param_conditions.all fun l => growth_param_conditions.all fun S => zero_section_properties (γ l S)).holds_for_and (growth_param_conditions.all fun l =>
    ((growth_param_conditions.all fun u => (zero_section_properties (h l u)).holds_for_and (growth_param_conditions.all fun j => mem_2 (h1 l u j) 0)).holds_for_and (mem_2 (h2 l) (k₁ l))).holds_for_and
      ((mem_2 (h3 l) (k₂ l)).holds_for_and (growth_param_conditions.all fun ι => growth_param_conditions.all fun κ => growth_param_conditions.all fun μ => growth_param_conditions.all fun l₁ => growth_param_conditions.all fun l₂ =>
        growth_param_conditions.all fun S => growth_param_conditions.all fun S' => mem_2 (h4 ι κ μ l₁ l₂ S S' l) (k₃ ι κ μ l₁ l₂ S S' l))))
  refine ⟨T, e', γ, f, q.mono fun e q L _ φ Z s => ?_⟩
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := q L φ Z s
  refine ⟨fun l S => ⟨(can.1 l S).map φ, field_extension_valuation_closure l S⟩, fun l => ?_⟩
  obtain ⟨⟨r1, r2⟩, real_inequality_convexity, zmod4_eval_ring_hom⟩ := existence_of_t_and_pi l
  refine ⟨⟨fun u => map φ (h l u), fun u => ⟨(r1 u).1, fun j => ?_⟩, _, r2.1, ?_⟩, ⟨_, real_inequality_convexity.1, ?_⟩,
    fun ι κ μ l₁ l₂ S S' => ⟨_, (zmod4_eval_ring_hom ι κ μ l₁ l₂ S S').1, ?_⟩⟩
  · have := ((r1 u).2 j).2
    rwa [map_mul] at this
  · simpa only [map_sub, map_pow, map_X, map_sum, map_mul, ((o.gen N K J G).2.2.2 L φ).2.1] using r2.2
  · have := real_inequality_convexity.2
    rw [mul_one, map_pow, map_X] at this
    convert this using 1
    funext u
    rcases u with u | u <;> rfl
  · have := (zmod4_eval_ring_hom ι κ μ l₁ l₂ S S').2
    rwa [map_mul, map_pow, map_X, uniform_lifting_and_separation.rel_map_commutes o.cramer] at this

end ideal_saturation_main_theorems.E
