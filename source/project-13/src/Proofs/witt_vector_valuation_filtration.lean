import Proofs.aux_data_witt_evaluation
import Proofs.graded_ideal_witt_constructions

section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def witt_vector_weight_submodule {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def coeff_bound_witt_vector_valuation_filtration_2 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ witt_vector_weight_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end

def valuation_axioms_witt_vector_valuation_filtration_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (witt_vector_weight_submodule p K n x) ∧ (1 : S) ∈ witt_vector_weight_submodule p K n x 0 ∧
    (∀ a b y z, y ∈ witt_vector_weight_submodule p K n x a → z ∈ witt_vector_weight_submodule p K n x b → y * z ∈ witt_vector_weight_submodule p K n x (a + b)) ∧
    (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K n x 1 (x l)) ∧ (∀ m : ℤ, coeff_bound_witt_vector_valuation_filtration_2 p K n x 0 m) ∧
    (∀ (c : ℕ) a b, coeff_bound_witt_vector_valuation_filtration_2 p K n x c a → coeff_bound_witt_vector_valuation_filtration_2 p K n x c b → coeff_bound_witt_vector_valuation_filtration_2 p K n x c (a + b) ∧
        coeff_bound_witt_vector_valuation_filtration_2 p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, coeff_bound_witt_vector_valuation_filtration_2 p K n x c a → coeff_bound_witt_vector_valuation_filtration_2 p K n x c' b →
        coeff_bound_witt_vector_valuation_filtration_2 p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K n x c (y l)) →
      witt_vector_weight_submodule p K n y k ≤ witt_vector_weight_submodule p K n x (c * k)

def teichmuller_extension : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    coeff_bound_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ witt_vector_weight_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ witt_vector_weight_submodule p K n x ((c + 1) * k : ℕ)

def polynomial_root_extension : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ witt_vector_weight_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ witt_vector_weight_submodule p K n x k

def action_2 {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def hasse_deriv_identity : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j =
        (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1),
          (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)

def hensel_lift_witt_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i =>
        (Θ i).coeff 0

def jacobian_valuation_substitution : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (p : ℕ)
    [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (k : ℝ),
      0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (x : tree_lift_data p (σ ⊕ ν) Ω)
        (β : WittVector p Ω)
      (Z : tree_lift_data p ζ Ω), let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)
      Function.Injective (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x) →
          (eval_split_vars_hom c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, eval_split_vars_hom c' x 𝒜.D * Z i = poly_eval_via_split_hom c' x 0 (𝒜.z f i)) → eval_split_vars_hom c' x 𝒜.D * β =
          poly_eval_via_split_hom c' x 0 (𝒜.β f) →
      ∃ y ∈ witt_vector_weight_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Z k,
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k, 𝒜.witt_vector_height_bounds p n c f Q₀ R

abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure hasse_deriv_condition {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (eval_split_vars_hom c x ℬ.D) →
    let χ := eval_split_vars_hom c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, eval_split_vars_hom c x ℬ.D * β = poly_eval_via_split_hom c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, eval_split_vars_hom c x ℬ.D * Z w = poly_eval_via_split_hom c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
            (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
            (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := eval_split_vars_hom c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 =
          𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      eval_split_vars_hom c x ℬ.D ≠ 0

def power_sum_identity_witt_vector_valuation_filtration_2 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, action_2 ε i ^ E

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

end

end

section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem valuation_single_finsupp_witt_vector_valuation_filtration_2 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : tree_node_tree_pullback_submodule dep) (e : ℕ) :
    degree_2 p (1 : ι → ℝ) (Finsupp.single w e) = e * monomial_weight p w := by
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem ev_monomial_coefficient_factorization (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S]
    [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : tree_node_tree_pullback_submodule dep) (e : ℕ) (a : grid_index_type dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) =
        (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) =
      monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]

theorem teichmuller_evaluation_decomposition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type}
    [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : grid_index_type fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : grid_index_type fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        degree_2 p 1 a = m * ((p : ℝ) / p ^ n) + degree_2 p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [degree_2]⟩
  next w e a _ he ih =>
    rw [ev_monomial_coefficient_factorization, weighted_sum_additive_in_finsupp, valuation_single_finsupp_witt_vector_valuation_filtration_2]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * monomial_weight (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + degree_2 p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + degree_2 p 1 b
          rw [hd]
          simp only [monomial_weight, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (tree_node_tree_pullback_submodule fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t)
              (ev_monomial_coefficient_factorization p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [weighted_sum_additive_in_finsupp, valuation_single_finsupp_witt_vector_valuation_filtration_2, hd]
        simp only [monomial_weight, id]
        ring

theorem teichmuller_extension_preserves_valuation_growth : teichmuller_extension := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu boolean_component_weight y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, h_matrix_identity⟩ := Submodule.mem_map.1 (boolean_component_weight 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at h_matrix_identity
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have h_log_le_transfer : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have total_coeff_degree : degree_2 p 1 a ≤ k := (mem_closed_sublevel_iff.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases teichmuller_evaluation_decomposition p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ degree_2 p 1 b := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) b
  have integrality_iff_real_cast : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [h_log_le_transfer]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have h_nat_degree_bound : monomial b (1 : K) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : η => n) K 1 (degree_2 p 1 b) :=
      mem_closed_sublevel_iff.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1,
      mem_closed_sublevel_iff.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, h_matrix_identity]⟩
  refine (mem_closed_sublevel_iff.1 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hP (k * p ^ (n - 1) - m)) h_nat_degree_bound) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← h_log_le_transfer]
    ring
  have eval_rename_sum_inr_eq_aeval_map : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, eval_rename_sum_inr_eq_aeval_map]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) integrality_iff_real_cast]

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

end

end

section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

namespace lattice_reduction_core

theorem aeval_in_filtered_submodule_filtration_submodule_properties {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have house_pow_le_pow_house : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have h_nat_degree_bound : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add,
            Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (house_pow_le_pow_house v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (h_nat_degree_bound m))

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem set_monotone_in_radius_gauss_norm_submodule : Monotone (witt_vector_weight_submodule p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, mem_closed_sublevel_iff.2 fun m hm => (mem_closed_sublevel_iff.1 hQ m hm).trans hab, rfl⟩

theorem level_set_mul {a b : ℝ} {y z : S} (hy : y ∈ witt_vector_weight_submodule p K n x a)
    (hz : z ∈ witt_vector_weight_submodule p K n x b) :
    y * z ∈ witt_vector_weight_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR, by simp⟩

theorem identity_in_set_at_zero : (1 : S) ∈ witt_vector_weight_submodule p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, mem_closed_sublevel_iff.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [degree_2]
  · exact absurd rfl hm

theorem int_mul_preserves_filtration (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ witt_vector_weight_submodule p K n x γ) :
    (m : S) * y ∈ witt_vector_weight_submodule p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem coeff_in_filtered_submodule (v : tree_node_tree_pullback_submodule fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ witt_vector_weight_submodule p K n x (monomial_weight p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, mem_closed_sublevel_iff.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [degree_2, Finsupp.weight_single]

theorem esymm_eval_in_filtration {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ witt_vector_weight_submodule p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with h_b_le_n | h_b_le_n
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact h_b_le_n)]
    simp
  · have H_product_rule : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [H_product_rule, hcard, Nat.sub_sub_self h_b_le_n] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have quadratic_form_bound_by_rank : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [quadratic_form_bound_by_rank]
    have boolean_component_weight : (x l).coeff 0 ∈ witt_vector_weight_submodule p K n x ((p : ℝ) / p ^ n) := by
      simpa [monomial_weight] using coeff_in_filtered_submodule (K := K) x (⟨(l, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using boolean_component_weight
    · simpa using neg_mem boolean_component_weight

theorem power_sum_in_filtered_submodule {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ witt_vector_weight_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      witt_vector_weight_submodule p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := int_mul_preserves_filtration x (N : ℤ) (identity_in_set_at_zero (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := int_mul_preserves_filtration x ((-1) ^ (a + 1) * a)
            (esymm_eval_in_filtration (K := K) x e hn he ha)
        push_cast at h
        refine set_monotone_in_radius_gauss_norm_submodule (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have h_c_sq_bound_2 : 0 < c.1 ∧ c.1 < a := by simpa using norm_inv_two_complex_le_one
        have h := int_mul_preserves_filtration x ((-1) ^ c.1)
          (level_set_mul x (esymm_eval_in_filtration (K := K) x e hn he h_c_sq_bound_2.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine set_monotone_in_radius_gauss_norm_submodule (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a

variable (K n) in
def span_filtration_module {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ witt_vector_weight_submodule p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}

theorem span_filtration_monotone {N : ℕ} (e : Fin N → S) : Monotone (span_filtration_module K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, set_monotone_in_radius_gauss_norm_submodule x (by linarith) hs, rfl⟩

theorem one_in_filtered_submodule {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ span_filtration_module K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using identity_in_set_at_zero (K := K) (n := n) x, by
      funext i; simp⟩

theorem filtered_submodule_mul_closed {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ span_filtration_module K n x e a) (hg : g ∈ span_filtration_module K n x e b) :
        f * g ∈ span_filtration_module K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold span_filtration_module at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t,
      set_monotone_in_radius_gauss_norm_submodule x (le_of_eq ?_) (level_set_mul x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring

theorem sum_of_filtration_element {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ span_filtration_module K n x e γ) : ∑ i, f i ∈ witt_vector_weight_submodule p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : span_filtration_module K n x e γ ≤ (witt_vector_weight_submodule p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := level_set_mul x hs (power_sum_in_filtered_submodule (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ witt_vector_weight_submodule p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h

end

end lattice_reduction_core

open lattice_reduction_core in
theorem polynomial_root_extension_valuation_sum_bound : polynomial_root_extension := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sum_of_filtration_element x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine aeval_in_filtered_submodule_filtration_submodule_properties (span_filtration_module K n x e) (span_filtration_monotone x e) (one_in_filtered_submodule x e)
    (fun a b f g => filtered_submodule_mul_closed x e) (fun v => (1 : Option η → ℝ) v.1.1 * monomial_weight p v) _ ?_ Q k
    fun m hm => mem_closed_sublevel_iff.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, set_monotone_in_radius_gauss_norm_submodule x (le_of_eq (by simp [monomial_weight]))
        (identity_in_set_at_zero (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by
        simpa [monomial_weight] using coeff_in_filtered_submodule (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

end

end
