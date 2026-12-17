import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
namespace iterative_closure_stabilization
open Polynomial NumberField Finset
open Polynomial.Bivariate (swap)
open scoped Classical

variable {L : Type}

def iterative_closure (iterate_99 : L → Finset L) (bad_set_complement : Finset L) (x : L) (i : ℕ) : Finset L :=
  Nat.rec (motive := fun _ => Finset L) {x} (fun _ R => R ∪ (R \ bad_set_complement).biUnion iterate_99) i

variable (iterate_99 : L → Finset L) (bad_set_complement : Finset L) (x : L)

theorem iterative_closure_monotone : Monotone (iterative_closure iterate_99 bad_set_complement x) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem iterative_closure_inductive_bound (I : ℕ → L → Prop) (m : ℕ) (h0 : I 0 x)
    (hs : ∀ i v v', i < m → I i v → v ∉ bad_set_complement → v' ∈ iterate_99 v → I (i + 1) v') :
    ∀ i ≤ m, ∀ v ∈ iterative_closure iterate_99 bad_set_complement x i, ∃ j ≤ i, I j v := by
  intro i
  induction i with
  | zero => intro _ v ratio_le_sum_cross; exact ⟨0, le_rfl, by rw [mem_singleton.1 ratio_le_sum_cross]; exact h0⟩
  | succ i ih =>
    intro hi v ratio_le_sum_cross
    rcases mem_union.1 ratio_le_sum_cross with ratio_le_sum_cross | ratio_le_sum_cross
    · obtain ⟨j, hj, h⟩ := ih (by omega) v ratio_le_sum_cross
      exact ⟨j, by omega, h⟩
    · obtain ⟨u, hu, ratio_le_sum_cross⟩ := mem_biUnion.1 ratio_le_sum_cross
      obtain ⟨j, hj, h⟩ := ih (by omega) u (mem_sdiff.1 hu).1
      exact ⟨j + 1, by omega, hs j u v (by omega) h (mem_sdiff.1 hu).2 ratio_le_sum_cross⟩

theorem mono_submodule_stabilizes (m : ℕ) (hc : (iterative_closure iterate_99 bad_set_complement x m).card ≤ m) :
    ∃ i < m, iterative_closure iterate_99 bad_set_complement x (i + 1) = iterative_closure iterate_99 bad_set_complement x i := by
  by_contra h
  push Not at h
  have : ∀ i ≤ m, i + 1 ≤ (iterative_closure iterate_99 bad_set_complement x i).card := by
    intro i
    induction i with
    | zero => intro _; simp [iterative_closure]
    | succ i ih =>
      intro hi
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨iterative_closure_monotone iterate_99 bad_set_complement x (Nat.le_succ i), (h i (by omega)).symm⟩)
      have := ih (by omega)
      simp only [Nat.succ_eq_add_one] at *
      omega
  have := this m le_rfl
  omega

theorem closure_eq_refl_trans_gen (i : ℕ) (hs : iterative_closure iterate_99 bad_set_complement x (i + 1) = iterative_closure iterate_99 bad_set_complement x i)
    (hB : ∀ v ∈ iterative_closure iterate_99 bad_set_complement x i, v ∉ bad_set_complement) (v : L) :
    v ∈ iterative_closure iterate_99 bad_set_complement x i ↔ Relation.ReflTransGen (fun a b => b ∈ iterate_99 a) x v := by
  constructor
  · intro ratio_le_sum_cross
    obtain ⟨_, _, h⟩ := iterative_closure_inductive_bound iterate_99 bad_set_complement x (fun _ v => Relation.ReflTransGen (fun a b => b ∈ iterate_99 a) x v) i .refl
      (fun _ _ _ _ h _ h' => h.tail h') i le_rfl v ratio_le_sum_cross
    exact h
  · intro h
    induction h with
    | refl => exact iterative_closure_monotone iterate_99 bad_set_complement x (Nat.zero_le i) (mem_singleton_self x)
    | tail _ h' ih =>
      rw [← hs]
      exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2 ⟨ih, hB _ ih⟩, h'⟩)

end iterative_closure_stabilization

open iterative_closure_stabilization Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

theorem bounded_rational_projection_from_linear_map : place_weight_properties → grid_pair → lie_adjugation_intertwining → weight_decomposition_proximity := by
  intro gauss_to_place_weight e2 phi_preserves_sum_condition K L _ _ _ _ S relation_data_fast_growing_bounds_algebraic O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD hC
  obtain ⟨bad_set_complement, hB, cone_satisfaction_2⟩ := e2 K L S relation_data_fast_growing_bounds_algebraic O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨det_function_exists, -, -, r₁, r₂, r₁₂, -, -⟩ := hD
  set iterate_99 : L → Finset L := fun v => (matrix_factorization_consequence O₁ v).biUnion fun y => matrix_factorization_consequence (swap O₂) y with hnx
  have reduce_polynomial_identity_to_S : matrix_reduction_relation O₁ O₂ = fun a b => b ∈ iterate_99 a := by
    funext a b; simp [matrix_reduction_relation, hnx]
  have dist := gauss_to_place_weight K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hU : (1 : ℝ) ≤ S.U := le_trans (by exact_mod_cast finrank_pos) S.hU
  have hwt : 0 ≤ S.Λ.wt := sum_nonneg fun w hw => ((dist 0 0 0).1 w hw).le
  have hm := S.P.m_ge_three
  have hM : 1 ≤ S.P.M := by have := S.P.hM; omega
  have hM' : 1 ≤ S.P.M' := le_trans (by have := S.P.hQ; have := S.P.hD; exact Nat.succ_le_of_lt (by positivity)) S.P.hM'
  have hT : 16 * S.P.m ≤ S.P.T := by
    refine le_trans ?_ S.P.hT
    calc 16 * S.P.m = 16 * 1 * S.P.m ^ 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  have hs₀ : 1 ≤ S.P.s₀ := Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  have hE : 1 ≤ S.P.E := le_trans (by have := S.P.hs₁; exact Nat.succ_le_of_lt (by
    have : 0 < S.P.s₁ := by omega
    positivity)) S.P.hE
  have hG : (1 : ℝ) ≤ 12 * S.P.m * S.P.galois_module_structure_galois_lattice_decomposition := by
    have : 1 ≤ 12 * S.P.m * S.P.galois_module_structure_galois_lattice_decomposition := Nat.succ_le_of_lt (by unfold sieve_parameter_conditions.galois_module_structure_galois_lattice_decomposition; positivity)
    exact_mod_cast this
  let I : L → ℕ → L → Prop := fun x i v => (∃ n, n + 2 * i = 2 * S.P.m + 2 ∧ fundamental_strip relation_data_fast_growing_bounds_algebraic n v) ∧
    S.P.E * S.A.hh v ≤ (i + 1) * (12 * S.P.m * S.P.galois_module_structure_galois_lattice_decomposition) * S.U ∧ S.P.s₀ * S.A.hh v ≤ S.U ∧
    S.P.T * S.weight_same_embedding τ₁ x v ≤ 2 * i * S.Λ.wt ∧ S.P.T * S.weight_same_embedding τ₂ x v ≤ 2 * i * S.Λ.wt
  have hI0 : ∀ x ∈ S.X, I (S.s x) 0 (S.s x) := by
    intro x hx
    have h := (S.structure_property_gamma x hx).2.2
    have h0 := S.A.nonneg (S.s x)
    have a : (1 : ℝ) ≤ S.P.s₀ := by exact_mod_cast hs₀
    have b : (1 : ℝ) ≤ S.P.E := by exact_mod_cast hE
    refine ⟨⟨_, rfl, (det_function_exists.2 x hx).1⟩, ?_, ?_, ?_, ?_⟩
    · have : S.P.E * S.A.hh (S.s x) ≤ S.U := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.E) h0]
      push_cast; nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ S.P.s₀) h0]
    · simp [mirror_pair_structure.weight_same_embedding, (dist _ 0 0).2.2.2.1 S.P.hD]
    · simp [mirror_pair_structure.weight_same_embedding, (dist _ 0 0).2.2.2.1 S.P.hD]
  have nilpotent_approx_bound : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  have hI : ∀ x ∈ S.X, ∀ i ≤ S.P.m, ∀ v ∈ iterative_closure iterate_99 bad_set_complement (S.s x) i, ∃ j ≤ i, I (S.s x) j v := by
    intro x hx
    refine iterative_closure_inductive_bound iterate_99 bad_set_complement _ (I (S.s x)) S.P.m (hI0 x hx) ?_
    rintro i v v' hi ⟨⟨n, hn, hd⟩, h₁, -, h₃, h₄⟩ ratio_le_sum_cross hv'
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    obtain ⟨y, hy, hv'⟩ := mem_biUnion.1 hv'
    obtain ⟨g₁, g₂⟩ := (cone_satisfaction_2 v ratio_le_sum_cross n hd).2.2 y hy
    obtain ⟨g₂, hd'⟩ := g₂ v' hv'
    obtain ⟨k₁, k₂, k₃, k₄⟩ := phi_preserves_sum_condition K L S ρ₁ ρ₂ τ₁ τ₂ v y v' i r₁.1 r₁₂ r₂.2.1 hi.le g₁ g₂ h₁
    have t₁ : S.weight_same_embedding τ₁ (S.s x) v' ≤ S.weight_same_embedding τ₁ (S.s x) v + S.weight_same_embedding τ₁ v v' := (dist _ _ _).2.2.1
    have t₂ : S.weight_same_embedding τ₂ (S.s x) v' ≤ S.weight_same_embedding τ₂ (S.s x) v + S.weight_same_embedding τ₂ v v' := (dist _ _ _).2.2.1
    refine ⟨⟨n, by omega, hd'⟩, ?_, k₂, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₁ nilpotent_approx_bound]
    · push_cast; nlinarith [mul_le_mul_of_nonneg_left t₂ nilpotent_approx_bound]
  have of_target : ∀ (b : ℝ) (j : ℕ), j ≤ S.P.m → S.P.T * b ≤ 2 * j * S.Λ.wt → 8 * b ≤ S.Λ.wt := by
    intro b j hj h
    have a : (16 : ℝ) * S.P.m ≤ S.P.T := by exact_mod_cast hT
    have a' : (j : ℝ) ≤ S.P.m := by exact_mod_cast hj
    have a'' : (3 : ℝ) ≤ S.P.m := by exact_mod_cast hm
    by_contra hb
    push Not at hb
    nlinarith [mul_le_mul_of_nonneg_right a' hwt, mul_le_mul_of_nonneg_right a hwt]
  refine ⟨bad_set_complement.biUnion fun b => S.X.filter fun x => b ∈ iterative_closure iterate_99 bad_set_complement (S.s x) S.P.m, ?_, ?_⟩
  · refine (card_biUnion_le_card_mul _ _ S.P.m fun b _ => ?_).trans ?_
    · rw [← card_image_of_injective _ S.s.injective]
      refine hC (τ₁.u S.s b) _ fun v ratio_le_sum_cross => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ratio_le_sum_cross
      obtain ⟨hx, hb⟩ := mem_filter.1 hx
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl b hb
      exact ⟨(hI0 x hx).2.2.1, of_target _ j hj h.2.2.2.1⟩
    · calc _ ≤ 3 * S.P.m * S.P.aux_expression * S.P.m := Nat.mul_le_mul_right _ hB
        _ = _ := by unfold sieve_parameter_conditions.fail; ring
  · intro x hx hF
    have hoff : ∀ v ∈ iterative_closure iterate_99 bad_set_complement (S.s x) S.P.m, v ∉ bad_set_complement := fun v ratio_le_sum_cross hb =>
      hF (mem_biUnion.2 ⟨v, hb, mem_filter.2 ⟨hx, ratio_le_sum_cross⟩⟩)
    have hcard : (iterative_closure iterate_99 bad_set_complement (S.s x) S.P.m).card ≤ S.P.m := by
      refine hC (τ₁.u S.s (S.s x)) _ fun v ratio_le_sum_cross => ?_
      obtain ⟨j, hj, h⟩ := hI x hx _ le_rfl v ratio_le_sum_cross
      refine ⟨h.2.2.1, ?_⟩
      rw [(dist _ _ 0).2.1]
      exact of_target _ j hj h.2.2.2.1
    obtain ⟨i, hi, hs⟩ := mono_submodule_stabilizes iterate_99 bad_set_complement (S.s x) _ hcard
    have hsub := iterative_closure_monotone iterate_99 bad_set_complement (S.s x) hi.le
    refine ⟨iterative_closure iterate_99 bad_set_complement (S.s x) i, fun v => ?_, (card_le_card hsub).trans hcard, fun v ratio_le_sum_cross => ?_⟩
    · rw [reduce_polynomial_identity_to_S]; exact closure_eq_refl_trans_gen iterate_99 bad_set_complement _ i hs (fun v ratio_le_sum_cross => hoff v (hsub ratio_le_sum_cross)) v
    · obtain ⟨j, hj, ⟨n, hn, hd⟩, -, -, -, h⟩ := hI x hx i hi.le v ratio_le_sum_cross
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have g := cone_satisfaction_2 v (hoff v (hsub ratio_le_sum_cross)) n hd
      refine ⟨g.1, g.2.1, h.trans ?_⟩
      have : (j : ℝ) ≤ S.P.m := by exact_mod_cast (by omega : j ≤ S.P.m)
      gcongr

end height_comparison_framework.valuation_compatible_data
