import Proofs.computable_poly_axioms
import Proofs.nat_size_typeclass

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

structure hypotheses : Prop where
  code : eval_ring_homomorphism_properties
  poly_axioms : computable_polynomial_axioms
  enum : computable_relation_axioms
  tree_weight_function : computable_enumeration_axioms
  arith_def_axioms : arithmetically_definable_relation_axioms
  term : recursion_scheme_axioms
  empty : computable_repred_separation
  bounded : V.algebraic_independence_bounding.polynomial_l1_norm_height

def equivalent_characters {ι k k' : Type} [CommRing k] [CommRing k'] (x : ι → k) (x' : ι → k') : Prop :=
  ∀ p : MvPolynomial ι ℤ, aeval x p = 0 ↔ aeval x' p = 0

def bounded_complexity_transcendence_main_implications {V : Type} (b : ℕ) (R : (V → ℂ) → Prop) : Prop := ∃ (E : List signed_nat_list) (v : ℕ → Option V), encode E ≤ b ∧
  ∀ y, R y ↔ satisfiable_by_interleave E fun i => (v i).elim 0 y

structure reduction_problem_data : Type 2 where
  P : Type
  [size : has_nat_size P]
  X : P → Type 1
  V : P → Type
  rep : ∀ π, X π → (V π → ℂ) → Prop
  ex : ∀ π x, ∃ y, rep π x y

attribute [instance] reduction_problem_data.size

structure Hom (Γ' Γ : reduction_problem_data) : Type 1 where
  par : Γ'.P → Γ.P
  chain_from_atTop_convergence : admissible_growth par
  pt : ∀ {π}, Γ'.X π → Γ.X (par π)
  var : ∀ π, Γ.V (par π) → Γ'.V π
  rep : ∀ π x y, Γ'.rep π x y → Γ.rep (par π) (pt x) (y ∘ var π)

namespace reduction_problem_data

abbrev lift_to_extended_index (P : Type) [has_nat_size P] : reduction_problem_data := ⟨P, fun _ => PUnit, fun _ => Empty, fun _ _ _ => True, fun _ _ => ⟨0, trivial⟩⟩

variable (Γ : reduction_problem_data)

abbrev top_index (J : Γ.P → Type) : reduction_problem_data :=
  ⟨Σ π, J π, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev map_nat_indexed : reduction_problem_data := ⟨Γ.P × ℕ, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev color_count (W : Γ.P → Type) : reduction_problem_data := ⟨Γ.P, fun π => Γ.X π × (W π → ℂ), fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ x.2 = y ∘ .inr, fun π x =>
    let ⟨y, h⟩ := Γ.ex π x.1; ⟨Sum.elim y x.2, h, rfl⟩⟩

abbrev ext (Y : ∀ π, Γ.X π → Type 1) (W : Γ.P → Type) (r : ∀ π x, Y π x → (W π → ℂ) → Prop)
    (h : ∀ π x a, ∃ y, r π x a y) : reduction_problem_data := ⟨Γ.P, fun π => Σ x, Y π x, fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ r π x.1 x.2 (y ∘ .inr), fun π x =>
    let ⟨y, hy⟩ := Γ.ex π x.1; let ⟨y', hy'⟩ := h π x.1 x.2; ⟨Sum.elim y y', hy, hy'⟩⟩

end reduction_problem_data

namespace Hom
variable {Γ Γ' Γ'' : reduction_problem_data}

def id_2 (Γ : reduction_problem_data) : Hom Γ Γ := ⟨fun π => π, .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def trans (ρ' : Hom Γ'' Γ') (ρ : Hom Γ' Γ) : Hom Γ'' Γ := ⟨fun π => ρ.par (ρ'.par π), ρ.chain_from_atTop_convergence.comp ρ'.chain_from_atTop_convergence,
  fun x => ρ.pt (ρ'.pt x), fun π v => ρ'.var π (ρ.var _ v), fun π x y h => ρ.rep _ _ _ (ρ'.rep π x y h)⟩

def proj_sigma (Γ : reduction_problem_data) (J : Γ.P → Type) : Hom (Γ.top_index J) Γ :=
  ⟨fun p => p.1, .approx_pi .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def proj_nat_indexed (Γ : reduction_problem_data) : Hom Γ.map_nat_indexed Γ := ⟨fun p => p.1, .fst_3 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def incl_extended (Γ : reduction_problem_data) (W : Γ.P → Type) : Hom (Γ.color_count W) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def incl_extended_general (Γ : reduction_problem_data) (Y W r h) : Hom (Γ.ext Y W r h) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def toconfiguration_type_transcendence_size_parameter_2 (ρ : Hom Γ' Γ) {J : Γ.P → Type} (j : ∀ π, J (ρ.par π)) : Hom Γ' (Γ.top_index J) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.chain_from_atTop_convergence.sigma_mk j, ρ.pt, ρ.var, ρ.rep⟩

def lift_nat_indexed (ρ : Hom Γ' Γ) {n : Γ'.P → ℕ} (h : admissible_growth n) : Hom Γ' Γ.map_nat_indexed :=
  ⟨fun π => (ρ.par π, n π), ρ.chain_from_atTop_convergence.prod_mk_2 h, ρ.pt, ρ.var, ρ.rep⟩

def top_index (ρ : Hom Γ' Γ) (J : Γ.P → Type) : Hom (Γ'.top_index fun π => J (ρ.par π)) (Γ.top_index J) :=
  ((proj_sigma Γ' _).trans ρ).toconfiguration_type_transcendence_size_parameter_2 fun p => p.2

def map_nat_indexed (ρ : Hom Γ' Γ) : Hom Γ'.map_nat_indexed Γ.map_nat_indexed := ((proj_nat_indexed Γ').trans ρ).lift_nat_indexed (n := fun p => p.2) (.snd .id')

def color_count (ρ : Hom Γ' Γ) (W : Γ.P → Type) : Hom (Γ'.color_count fun π => W (ρ.par π)) (Γ.color_count W) :=
  ⟨ρ.par, ρ.chain_from_atTop_convergence, fun x => (ρ.pt x.1, x.2), fun π => Sum.map (ρ.var π) id, fun π x _ h => ⟨ρ.rep π x.1 _ h.1, h.2⟩⟩

end Hom

variable (Γ : reduction_problem_data)

def norm_decomposition (R : ∀ π, Γ.X π → Prop) : Prop := ∃ c : Γ.P → ℕ, admissible_growth c ∧ ∀ π, ∃ R' : (Γ.V π → ℂ) → Prop, bounded_complexity_transcendence_main_implications (c π) R' ∧
  ∀ x y, Γ.rep π x y → (R π x ↔ R' y)

def is_section_transcendence_main_implications (φ : ∀ π, Γ.X π → ℂ) : Prop := norm_decomposition (Γ.color_count fun _ => Unit) fun π x => x.2 () = φ π x.1

def is_section_with_fiber (W : Γ.P → Type) (φ : ∀ π, Γ.X π → W π → ℂ) : Prop := is_section_transcendence_main_implications (Γ.top_index W) fun p x => φ p.1 x p.2

variable {Γ} {Γ' : reduction_problem_data}

theorem bounded_complexity_transcendence_main_implications.reindex_chain {V V' : Type} {b : ℕ} {R : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (e : V → V') :
    bounded_complexity_transcendence_main_implications b fun y : V' → ℂ => R (y ∘ e) := by
  obtain ⟨E, v, le, h⟩ := h
  refine ⟨E, fun i => (v i).map e, le, fun y => (h _).trans ?_⟩
  congr! 2 with i
  beta_reduce
  cases v i <;> rfl

theorem norm_decomposition.pull {R} (h : norm_decomposition Γ R) (ρ : Hom Γ' Γ) : norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) := by
  obtain ⟨c, t, h⟩ := h
  refine ⟨fun π => c (ρ.par π), t.comp ρ.chain_from_atTop_convergence, fun π => ?_⟩
  obtain ⟨R', d, h⟩ := h (ρ.par π)
  exact ⟨_, d.reindex_chain (ρ.var π), fun x y r => h _ _ (ρ.rep π x y r)⟩

theorem norm_decomposition.congr {R S} (h : norm_decomposition Γ R) (e : ∀ π x, S π x ↔ R π x) : norm_decomposition Γ S := by
  rwa [show S = R from funext fun π => funext fun x => propext (e π x)]

theorem is_section_transcendence_main_implications.pull {φ} (h : is_section_transcendence_main_implications Γ φ) (ρ : Hom Γ' Γ) : is_section_transcendence_main_implications Γ' fun π x => φ (ρ.par π) (ρ.pt x) :=
  norm_decomposition.pull h (ρ.color_count _)

theorem is_section_transcendence_main_implications.congr {φ ψ} (h : is_section_transcendence_main_implications Γ φ) (e : ∀ π x, ψ π x = φ π x) : is_section_transcendence_main_implications Γ ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem is_section_with_fiber.pull {W φ} (h : is_section_with_fiber Γ W φ) (ρ : Hom Γ' Γ) :
    is_section_with_fiber Γ' (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := is_section_transcendence_main_implications.pull h (ρ.top_index W)

theorem is_section_with_fiber.forget_2 {W φ} (h : is_section_with_fiber Γ W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    is_section_transcendence_main_implications Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π) := is_section_transcendence_main_implications.pull h (ρ.toconfiguration_type_transcendence_size_parameter_2 j)

theorem is_section_with_fiber.intro {W : Γ.P → Type} {φ : ∀ π, Γ.X π → W π → ℂ} (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), is_section_transcendence_main_implications Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : is_section_with_fiber Γ W φ :=
  h _ (.proj_sigma Γ W) fun p => p.2

def bundle_section_predicate {P : Type} [has_nat_size P] (V : P → Type) (R : ∀ π, (V π → ℂ) → Prop) : Prop :=
  norm_decomposition ((reduction_problem_data.lift_to_extended_index P).color_count V) fun π x => R π x.2

end bounded_height_framework.algebraic_independence_bounding
