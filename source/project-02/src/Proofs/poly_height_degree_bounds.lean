import Proofs.countable_compactness_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.polynomial_height_and_algebraicity
open bounded_height_framework.algebraic_independence_bounding MvPolynomial
open scoped Classical

section Bounds
variable {σ : Type}

theorem conditional_polynomial_degree_bound {g : ℕ} {p : MvPolynomial σ ℤ} (h : V.algebraic_independence_bounding.bounded_height_number_field_structure g p) : mv_poly_size p ≤ g + 2 ^ g :=
  Nat.add_le_add h.1 h.2

theorem degree_is_minimal_level (p : MvPolynomial σ ℤ) : V.algebraic_independence_bounding.bounded_height_number_field_structure (mv_poly_size p) p :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

theorem degree_function_is_well_founded {P : Type} [has_nat_size P] {W : P → Type} {p : ∀ π, MvPolynomial (W π) ℤ} {g : P → ℕ} (hg : admissible_growth g)
    (h : ∀ π, V.algebraic_independence_bounding.bounded_height_number_field_structure (g π) (p π)) : admissible_growth fun π => mv_poly_size (p π) :=
  (hg.add ((admissible_growth.const 2).pow hg)).weight_dominate fun π => conditional_polynomial_degree_bound (h π)

variable (schanuel_style_algebraicity : V.algebraic_independence_bounding.polynomial_l1_norm_height)
include schanuel_style_algebraicity

theorem height_leq_monotone {g g' : ℕ} {P : MvPolynomial σ ℤ} (le : g ≤ g') (h : V.algebraic_independence_bounding.bounded_height_number_field_structure g P) : V.algebraic_independence_bounding.bounded_height_number_field_structure g' P :=
  (schanuel_style_algebraicity σ σ g g' P P).1 le h
theorem X_is_unit (i : σ) : V.algebraic_independence_bounding.bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) := (schanuel_style_algebraicity σ σ 0 0 0 0).2.2.1 i
theorem base_parameter_b {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : V.algebraic_independence_bounding.bounded_height_number_field_structure g (C m : MvPolynomial σ ℤ) :=
  (schanuel_style_algebraicity σ σ g g 0 0).2.2.2.1 m h
theorem height_of_neg {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.algebraic_independence_bounding.bounded_height_number_field_structure g P) : V.algebraic_independence_bounding.bounded_height_number_field_structure g (-P) :=
  (schanuel_style_algebraicity σ σ g g P P).2.2.2.2.1 h
theorem height_of_add {g : ℕ} {P Q : MvPolynomial σ ℤ} (h : V.algebraic_independence_bounding.bounded_height_number_field_structure g P) (h' : V.algebraic_independence_bounding.bounded_height_number_field_structure g Q) :
    V.algebraic_independence_bounding.bounded_height_number_field_structure (g + 1) (P + Q) := (schanuel_style_algebraicity σ σ g g P Q).2.2.2.2.2.1 h h'
theorem height_of_pow {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.algebraic_independence_bounding.bounded_height_number_field_structure g P) (k : ℕ) : V.algebraic_independence_bounding.bounded_height_number_field_structure (k * g) (P ^ k) :=
  (schanuel_style_algebraicity σ σ g g P P).2.2.2.2.2.2.2.1 h k
theorem height_of_rename_polynomial_height_and_algebraicity {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.algebraic_independence_bounding.bounded_height_number_field_structure g P) (f : σ → τ) :
    V.algebraic_independence_bounding.bounded_height_number_field_structure g (rename f P) := (schanuel_style_algebraicity σ τ g g P P).2.2.2.2.2.2.2.2.2.1 h f
theorem height_of_finset_sum_polynomial_height_and_algebraicity {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.algebraic_independence_bounding.bounded_height_number_field_structure g (f i)) :
    V.algebraic_independence_bounding.bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) := ((schanuel_style_algebraicity σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1
theorem height_of_finset_prod {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.algebraic_independence_bounding.bounded_height_number_field_structure g (f i)) :
    V.algebraic_independence_bounding.bounded_height_number_field_structure (s.card * g) (∏ i ∈ s, f i) := ((schanuel_style_algebraicity σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2
theorem height_of_matrix_det {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, V.algebraic_independence_bounding.bounded_height_number_field_structure g (M i j)) : V.algebraic_independence_bounding.bounded_height_number_field_structure (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (schanuel_style_algebraicity σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Bounds

theorem definable_monotone_in_bound {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (le : b ≤ b') : bounded_complexity_transcendence_main_implications b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

variable {Γ : reduction_problem_data}

theorem bounded_weakening_trivial {φ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) : is_section_with_fiber Γ (fun _ => Unit) fun π x _ => φ π x :=
  h.pull (Hom.proj_sigma Γ _)

theorem bounded_sum_direct_sum {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} {a' : ∀ π, Γ.X π → W' π → ℂ}
    (h : is_section_with_fiber Γ W a) (h' : is_section_with_fiber Γ W' a') :
    is_section_with_fiber Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  obtain ⟨B, hB, hle⟩ := hc.exists_bound_on_sigma
  obtain ⟨B', hB', hle'⟩ := hc'.exists_bound_on_sigma
  refine ⟨fun p => B p.1 + B' p.1, (hB.add hB').comp (admissible_growth.approx_pi admissible_growth.id'), fun p => ?_⟩
  obtain ⟨π, j⟩ := p
  cases j with
  | inl w =>
    obtain ⟨R, d, e⟩ := h ⟨π, w⟩
    exact ⟨R, definable_monotone_in_bound d ((hle π w).trans (Nat.le_add_right _ _)), e⟩
  | inr w =>
    obtain ⟨R, d, e⟩ := h' ⟨π, w⟩
    exact ⟨R, definable_monotone_in_bound d ((hle' π w).trans (Nat.le_add_left _ _)), e⟩

variable (schanuel_style_algebraicity : V.algebraic_independence_bounding.polynomial_l1_norm_height) (D : forcing_relation_axioms)

include D in
theorem bounded_evaluation_polynomial_height_and_algebraicity : is_section_transcendence_main_implications (Γ.color_count fun _ => Unit) fun _ x => x.2 () :=
  (D.var (Γ := Γ) fun _ => Unit).forget_2 (Hom.id_2 _) fun _ => ()

include D in
theorem bounded_extensionality {φ ψ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) (h' : is_section_transcendence_main_implications Γ ψ) : norm_decomposition Γ fun π x => φ π x = ψ π x :=
  D.subst (W := fun _ => Unit) (R := fun π x w => w () = ψ π x) (a := fun π x _ => φ π x) h' (bounded_weakening_trivial h)

include D in
theorem bounded_naturality_characterization {φ : ∀ π, Γ.X π → ℂ} (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), is_section_transcendence_main_implications Γ' a →
    norm_decomposition Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) : is_section_transcendence_main_implications Γ φ :=
  h _ (Hom.incl_extended Γ fun _ => Unit) (fun _ x => x.2 ()) (bounded_evaluation_polynomial_height_and_algebraicity D)

include schanuel_style_algebraicity D in
theorem aeval_preserves_bounded_coefficient_sum {W : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : admissible_growth fun π => mv_poly_size (p π)) (ha : is_section_with_fiber Γ W a) : is_section_transcendence_main_implications Γ fun π x => aeval (a π x) (p π) := by
  have hq : admissible_growth fun π => mv_poly_size (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) :=
    degree_function_is_well_founded (g := fun π => max 1 (mv_poly_size (p π)) + 1) (((admissible_growth.const 1).max hp).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact height_of_add schanuel_style_algebraicity (height_leq_monotone schanuel_style_algebraicity (le_max_left _ _) (X_is_unit schanuel_style_algebraicity _))
        (height_of_neg schanuel_style_algebraicity (height_of_rename_polynomial_height_and_algebraicity schanuel_style_algebraicity (height_leq_monotone schanuel_style_algebraicity (le_max_right _ _) (degree_is_minimal_level _)) _))
  have hz : norm_decomposition ((Γ.color_count fun _ => Unit).color_count fun π => Unit ⊕ W π) fun π x =>
      aeval x.2 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0 := D.zero _ hq
  have he : is_section_with_fiber (Γ.color_count fun _ => Unit) (fun π => Unit ⊕ W π) fun π x => Sum.elim x.2 (a π x.1) :=
    bounded_sum_direct_sum (D.var fun _ => Unit) (ha.pull (Hom.incl_extended Γ fun _ => Unit))
  have hs := D.subst (Γ := Γ.color_count fun _ => Unit) (W := fun π => Unit ⊕ W π)
    (R := fun π _ w => aeval w (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0) hz he
  refine hs.congr fun π x => ?_
  show x.2 () = aeval (a π x.1) (p π) ↔
    aeval (Sum.elim x.2 (a π x.1)) (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0
  rw [map_sub, aeval_X, aeval_rename, Sum.elim_comp_inr, sub_eq_zero]
  rfl

include schanuel_style_algebraicity D in
theorem constant_bounded_coefficient_sum {m : Γ.P → ℤ} (hm : admissible_growth m) : is_section_transcendence_main_implications Γ fun π _ => (m π : ℂ) :=
  (D.zero (Γ := Γ) (W := fun _ => Unit) (fun π => X () - C (m π))
    (degree_function_is_well_founded (g := fun π => max 1 (m π).natAbs + 1) (((admissible_growth.const 1).max hm.int_nat_abs).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact height_of_add schanuel_style_algebraicity (height_leq_monotone schanuel_style_algebraicity (le_max_left _ _) (X_is_unit schanuel_style_algebraicity _))
        (height_of_neg schanuel_style_algebraicity (base_parameter_b schanuel_style_algebraicity _ ((le_max_right _ _).trans Nat.lt_two_pow_self.le))))).congr fun π x => by
    simp [sub_eq_zero]

end bounded_height_framework.algebraic_independence_bounding.polynomial_height_and_algebraicity
