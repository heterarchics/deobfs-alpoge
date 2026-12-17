import Proofs.diophantine_approximation_conditions
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open scoped Classical

namespace family_constant_properties
variable {P : Type} [has_nat_size P]

def hom_map_reindex {P' : Type} [has_nat_size P'] (V : P → Type) (ρ : P' → P) (h : admissible_growth ρ) :
    Hom ((reduction_problem_data.lift_to_extended_index P').color_count fun π => V (ρ π)) ((reduction_problem_data.lift_to_extended_index P).color_count V) :=
  ⟨ρ, h, fun x => x, fun _ v => v, fun _ _ _ r => r⟩

def hom_sigma_lift {Γ' : reduction_problem_data} {V I : P → Type} (ρ : Hom Γ' ((reduction_problem_data.lift_to_extended_index P).color_count V)) (j : ∀ π, I (ρ.par π)) :
    Hom Γ' ((reduction_problem_data.lift_to_extended_index (Σ π, I π)).color_count fun p => V p.1) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.chain_from_atTop_convergence.sigma_mk j, fun x => ρ.pt x, ρ.var, ρ.rep⟩

theorem congr' {V : P → Type} {φ ψ : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), τ.k} (h : polynomial_data_structure V φ) (e : ∀ π τ, ψ π τ = φ π τ) :
    polynomial_data_structure V ψ := by
  have : ψ = φ := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem family_map {P' : Type} [has_nat_size P'] {V : P → Type} {φ : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), τ.k} {ρ : P' → P} (h : polynomial_data_structure V φ)
    (t : admissible_growth ρ) : polynomial_data_structure (fun π => V (ρ π)) fun π => φ (ρ π) :=
  ⟨fun π τ τ' σ e => h.map (ρ π) τ τ' σ e, h.cutoff_function_def.pull (hom_map_reindex V ρ t)⟩

theorem sum_not_inl_is_inr {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem family_cases (p : P → Prop) {c₁ : {π // p π} → ℕ} {c₂ : {π // ¬p π} → ℕ} (t₁ : admissible_growth c₁) (t₂ : admissible_growth c₂) :
    admissible_growth fun π => if h : p π then c₁ ⟨π, h⟩ else c₂ ⟨π, h⟩ := by
  obtain ⟨B₁, k₁, m₁, b₁⟩ := t₁
  obtain ⟨B₂, k₂, m₂, b₂⟩ := t₂
  refine ⟨fun n => B₁ n + B₂ n, Primrec.nat_add.to_comp.comp k₁ k₂, m₁.add m₂, fun π => ?_⟩
  dsimp only
  by_cases h : p π
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (b₁ ⟨π, h⟩).trans (Nat.le_add_right _ _)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (b₂ ⟨π, h⟩).trans (Nat.le_add_left _ _)

theorem cases' {V : P → Type} {f : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), τ.k} (p : P → Prop)
    (h₁ : polynomial_data_structure (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : polynomial_data_structure (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : polynomial_data_structure V f := by
  refine ⟨fun π τ τ' σ e => ?_, ?_⟩
  · by_cases hp : p π
    · exact h₁.map ⟨π, hp⟩ τ τ' σ e
    · exact h₂.map ⟨π, hp⟩ τ τ' σ e
  obtain ⟨c₁, t₁, d₁⟩ := h₁.cutoff_function_def
  obtain ⟨c₂, t₂, d₂⟩ := h₂.cutoff_function_def
  refine ⟨_, family_cases p t₁ t₂, fun π => ?_⟩
  by_cases hp : p π
  · obtain ⟨R, d, e⟩ := d₁ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact d
  · obtain ⟨R, d, e⟩ := d₂ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_right_of_eq_false (eq_false hp)]
    exact d

theorem constant_family_family_constant_properties (hd : forcing_relation_axioms) {V : P → Type} (a : ∀ π, V π) :
    is_section_transcendence_main_implications ((reduction_problem_data.lift_to_extended_index P).color_count V) fun π x => x.2 (a π) :=
  (hd.var (Γ := reduction_problem_data.lift_to_extended_index P) V).forget_2 (Hom.id_2 _) a

end family_constant_properties

open family_constant_properties in
theorem instance_transcendence_main_implications_2 : statement_d_alias := by
  intro hd ht
  refine
    { pull := fun h t => family_map h t
      atom := fun a => ⟨fun π τ τ' σ e => by rw [e]; rfl, constant_family_family_constant_properties hd a⟩
      nat := fun hn => ⟨fun π τ τ' σ _ => (map_natCast σ _).symm, ht.nat hn⟩
      zero := ⟨fun π τ τ' σ _ => (map_zero σ).symm, ht.zero⟩
      one := ⟨fun π τ τ' σ _ => (map_one σ).symm, ht.one⟩
      add := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_add, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.add hf.cutoff_function_def hg.cutoff_function_def⟩
      sub := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_sub, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.sub hf.cutoff_function_def hg.cutoff_function_def⟩
      mul := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_mul, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.mul hf.cutoff_function_def hg.cutoff_function_def⟩
      div := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_div₀, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.div hf.cutoff_function_def hg.cutoff_function_def⟩
      pow := fun hf hn => ⟨fun π τ τ' σ e => by rw [map_pow, hf.map π τ τ' σ e], ht.pow hf.cutoff_function_def hn⟩
      cases := fun p h₁ h₂ => cases' p h₁ h₂
      elim := ?_
      ite := ?_
      prod := ?_
      det := ?_ }
  · intro P _ V I J f j hI left_kernel_of_one_minus_eps
    refine cases' (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine congr' (hI _ Subtype.val (admissible_growth.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine congr' (left_kernel_of_one_minus_eps _ Subtype.val (admissible_growth.val .id') fun π => Classical.choose (sum_not_inl_is_inr _ π.2)) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (sum_not_inl_is_inr _ π.2))
  · intro P _ V I S f g hS hf hg
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · have hs : S π τ' = σ ∘ S π τ := funext fun i => hS.2.map ⟨π, i⟩ τ τ' σ e
      by_cases h0 : S π τ = 0
      · have h1 : S π τ' = 0 := by
          rw [hs, h0]
          funext i
          simp
        rw [if_pos h1, if_pos h0]
        exact hf.map π τ τ' σ e
      · have h1 : ¬S π τ' = 0 := fun h => h0 (funext fun i => by simpa [hs] using congrFun h i)
        rw [if_neg h1, if_neg h0]
        exact hg.map π τ τ' σ e
    · refine ht.ite ?_ hf.cutoff_function_def hg.cutoff_function_def
      exact norm_decomposition.congr (e := fun π x => funext_iff)
        (hd.h_defs_field hS.1 fun Γ' ρ j => ht.eq (hS.2.cutoff_function_def.pull (hom_sigma_lift ρ j)) ht.zero)
  · intro P _ V I _ S hS
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hS.2.map ⟨π, i⟩ τ τ' σ e
    · refine ht.prod ?_ fun Γ' ρ j _ => hS.2.cutoff_function_def.pull (hom_sigma_lift ρ j)
      exact hS.1.2.weight_dominate fun π => by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · intro P _ V n M hn hM
    have A := hM (Σ π, Fin (n π) × Fin (n π)) Sigma.fst (admissible_growth.approx_pi .id') Sigma.snd
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [RingHom.map_det]
      congr 1
      ext a b
      exact A.map ⟨π, (a, b)⟩ τ τ' σ e
    · exact ht.det hn (is_section_with_fiber.intro fun Γ' ρ j => A.cutoff_function_def.pull (hom_sigma_lift ρ j))

end bounded_height_framework.algebraic_independence_bounding
