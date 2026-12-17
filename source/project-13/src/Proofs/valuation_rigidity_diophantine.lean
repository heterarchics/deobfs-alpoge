import Proofs.bounded_height_growth_framework
import Proofs.diophantine_approx_height_bounds
import Proofs.height_data_distance
import Proofs.graded_ideal_witt_constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField IsDedekindDomain

abbrev pair_type_of_A_F (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def to_fin_conversion (w : pair_type_of_A_F L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : pair_type_of_A_F L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def normalized_valuation_ratio_core_diophantine_approximation (w : pair_type_of_A_F L) (q : ℕ) (y : L) : ℝ := (to_fin_conversion w y : ℝ) / (to_fin_conversion w (q : L) : ℝ)
def galois_valuation_fixed_point_core_diophantine_approximation (w : pair_type_of_A_F L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def valuation_rigid_element_core_diophantine_approximation (w : pair_type_of_A_F L) (y : L) : Prop := ∀ g, galois_valuation_fixed_point_core_diophantine_approximation w g → g y = y
end

def mv_eval_with_integer_and_ring_vars {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def eval_mod_p_integer_lift {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (mv_eval_with_integer_and_ring_vars c x) Θ
def witt_vector_truncation_agreement_core_diophantine_approximation {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def uniform_shift_bound_section_bundle_quotient {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ height_bound_algebraic_independence κ m J H ∧ aeval t H = 0

structure polynomial_data_structure (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  sc_nnreal : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  substitution_preserves_property : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  off_diagonal_block : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  holds_scheme_height_bounds : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (substitution_preserves_property f i).Monic
namespace polynomial_data_structure
variable {γ σ ν η ζ φ : Type} (𝒜 : polynomial_data_structure γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def representable : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (mv_eval_with_integer_and_ring_vars c x 𝒜.D) →
    eval_mod_p_integer_lift c x Θ 𝒜.W = 0 →
  IsUnit (eval_mod_p_integer_lift c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      eval_mod_p_integer_lift c x (eval_mod_p_integer_lift c x Θ (𝒜.sc_nnreal f i)) (𝒜.substitution_preserves_property f i) = 0
def witt_vector_height_bounds (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
    (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_lift_data p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : tree_lift_data p ζ S) (β : S), IsUnit ((mv_eval_with_integer_and_ring_vars c x 𝒜.D).coeff 0) → witt_vector_truncation_agreement_core_diophantine_approximation n (eval_mod_p_integer_lift c x Θ 𝒜.W) 0 →
    (∀ i, (mv_eval_with_integer_and_ring_vars c x 𝒜.D).coeff 0 * Y i = (eval_mod_p_integer_lift c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, witt_vector_truncation_agreement_core_diophantine_approximation n (mv_eval_with_integer_and_ring_vars c x 𝒜.D * Z i) (eval_mod_p_integer_lift c x (eval_mod_p_integer_lift c x Θ (𝒜.sc_nnreal f i)) (𝒜.off_diagonal_block f i))) →
    (mv_eval_with_integer_and_ring_vars c x 𝒜.D).coeff 0 * β = (eval_mod_p_integer_lift c x Θ (𝒜.be f)).coeff 0 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end polynomial_data_structure
structure auxiliary_structure_system_frame (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  lattice_elem_from_scalars : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  relfinrank_le_poly_degree : ∀ β, rk β ≤ s
  adjoin_single_finite_dim_le_degree : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace auxiliary_structure_system_frame
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def representable : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (mv_eval_with_integer_and_ring_vars c T 𝓜.dl) →
  eval_mod_p_integer_lift c T Θ 𝓜.W = 0 → (∀ f, mv_eval_with_integer_and_ring_vars c T 𝓜.dl * v f = eval_mod_p_integer_lift c T Θ (𝓜.el f)) →
  IsUnit (eval_mod_p_integer_lift c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ eval_mod_p_integer_lift c T (eval_mod_p_integer_lift c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, mv_eval_with_integer_and_ring_vars c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mv_eval_with_integer_and_ring_vars c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * mv_eval_with_integer_and_ring_vars c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.lattice_elem_from_scalars β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.lattice_elem_from_scalars (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  eval_mod_p_integer_lift c (fun i => (t i : L)) ϑ (𝓜.el f) / mv_eval_with_integer_and_ring_vars c (fun i => (t i : L)) 𝓜.dl
open Classical in
def sqrt_expression_nr (t : Fin s → ℚ) (ϑ : L) (w : pair_type_of_A_F L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end auxiliary_structure_system_frame
end bounded_height_framework.height_bound_implications.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem null_set_monotonicity (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ x ≤
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    have e : degree_2 p (fun l => τ l / c) a = degree_2 p τ a / c := by
      simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_closed_sublevel_iff.1 h a ha) hc.le
  have rel : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

end bounded_height_framework.height_bound_implications.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.shift_invariance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev witt_mv_polynomial (ι : Type) : Type := computable_with_exp_bound K fun _ : ι => n
def witt_vector_eval_hom {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : witt_mv_polynomial K n σ →ₐ[K] witt_mv_polynomial K n ι := ev K _ fun s => teichm_ller_lift p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : tree_lift_data p β (witt_mv_polynomial K n (α ⊕ β)) := fun l =>
  witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K (.inl a)) den * teichm_ller_lift p _ K (.inr l) - witt_vector_eval_hom p K
      (fun a => teichm_ller_lift p _ K (.inl a)) (num l)
def denominator_power_element : witt_mv_polynomial K n (α ⊕ β) := (witt_vector_eval_hom p K (fun a => teichm_ller_lift p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
def vanishing_on_rational_points (A : witt_mv_polynomial K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : tree_lift_data p (α ⊕ β) S),
  (witt_vector_eval_hom p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, witt_vector_eval_hom p K (x ∘ .inl) den * x (.inr l) = witt_vector_eval_hom p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def perturbed_point {ι κ : Type} (t : ℝ) (k : ℕ) (r : tree_lift_data p κ (witt_mv_polynomial K n ι)) : Submodule K (witt_mv_polynomial K n ι) :=
  (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap

def main_existence_property_witt_vector_polynomial_idioms [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  denominator_power_element p K n (β := β) den ≠ 0 → ∃ T : witt_mv_polynomial K n (α ⊕ β) →ₗ[K] witt_mv_polynomial K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        denominator_power_element p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ →
      T A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → vanishing_on_rational_points p K n den num A →
      denominator_power_element p K n den ^ (n * (b - t)) * T A ∈ perturbed_point p K n t b (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1
          (b + n * c * b : ℕ)
def derivative_filtration_bound : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : grid_index_type fun _ : ι => n) (A : witt_mv_polynomial K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ perturbed_point p K n t k (fun i => witt_vector_eval_hom p K (teichm_ller_lift p _ K) (F i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b →
  D p K I A ∈ perturbed_point p K n (t - degree_2 p 1 I) k (fun i => witt_vector_eval_hom p K (teichm_ller_lift p _ K) (F i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1
      (b + c * k)
def derivative_power_divisibility_witt_vector_polynomial_idioms : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : witt_mv_polynomial K n ι)
  (I : grid_index_type fun _ : ι => n), 0 < n → F.totalDegree ≤ c → degree_2 p 1 I < e →
  let g := (witt_vector_eval_hom p K (teichm_ller_lift p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', degree_2 p 1 I' ≤ degree_2 p 1 I ∧ x = D p K I' (g * A)} *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + c * e)
def pullback_compatibility : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (τ ∘ e) γ → pull p K n e A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ) ∧
  (∀ I, ∃ I', degree_2 p 1 I' = degree_2 p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : tree_lift_data p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (map_stab p _ K h) = map_stab p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : tree_lift_data p κ (witt_mv_polynomial K n σ)) (r' : tree_lift_data p κ' (witt_mv_polynomial K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, witt_vector_truncation_agreement_core_diophantine_approximation n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (evaluation_submodule_bounded_height_framework p K n k r).map (pull p K n e).toLinearMap ≤ evaluation_submodule_bounded_height_framework p K n k r'
def option_extension_property_witt_vector_polynomial_idioms_3 : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : witt_mv_polynomial K n ζ), 0 < n → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  ∃ R' : witt_mv_polynomial K n (Option ζ), R' ∈ weight_eq_submodule p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : tree_lift_data p (Option ζ) S) (y : tree_lift_data p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def localized_power (a : α) : witt_mv_polynomial K n (α ⊕ β) := (teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end

def derivation_height_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    main_existence_property_witt_vector_polynomial_idioms p K n den num) ∧ derivative_filtration_bound p K n ∧ derivative_power_divisibility_witt_vector_polynomial_idioms p K n ∧ pullback_compatibility p K n ∧ option_extension_property_witt_vector_polynomial_idioms_3 p K n
end bounded_height_framework.height_bound_implications.shift_invariance_bounds

end

end
