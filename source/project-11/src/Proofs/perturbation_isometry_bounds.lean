import Proofs.siegel_lattice_approximation
import Proofs.modular_encoding_invariance

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

section Points

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n}
  {κ κ₁ : ℝ} {l : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem fiberwise_independence {q : ℕ} [NeZero q] {E : σ → product_finite_type → ZMod q}
    (h : uniform_random_variable fun ω α => E α ω) (β : σ) : uniform_random_variable (E β) :=
  h.comp (probabilistic_independence_bounds.surj_hom_preserves_independence (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)

private theorem dist_bound_via_kronecker (hz : minkowski_functional_axioms ζ κ κ₁ l) (E E' : σ → product_finite_type → ZMod (p ^ n))
    (a : σ × Fin n → ℝ≥0) (hE : uniform_random_variable fun ω α => E α ω) (h_k_exists : uniform_random_variable fun ω α => E' α ω)
    (s : Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(probabilistic_independence_bounds.H fun ω => E α ω - E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ h_k_exists fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i : Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit : (fun x : σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0) + fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h : x.1 = β <;> simp [h, hβ]
    have sieve_exists : ∀ F : σ → product_finite_type → ZMod (p ^ n), (uniform_random_variable fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ h_k_exists, Finset.sum_insert hβ, sieve_exists E hE,
      sieve_exists E' h_k_exists]
    refine (shift_isometry _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (fiberwise_independence hE β) (fiberwise_independence h_k_exists β)

end Points

def perturbation_stability_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (P : Nat.Primes) (E E' : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (p p' : ℝ)
      (a : σ × Fin n → ℝ≥0),
    P ∈ S.prime_count_in_range → approximation_by_modular_encoding ((P : ℕ) ^ n) Z E p → approximation_by_modular_encoding ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.construct_jacket_instance P E a) (S.construct_jacket_instance P E' a) ≤ (∑ x, (a x : ℝ)) * S.def_lambda_bound (p + p')

theorem perturbation_stability_proof : perturbation_stability_prop := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE h_k_exists hpp
  have hp : 0 ≤ p + p' :=
    add_nonneg (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans h_k_exists.2)
  have nonvanishing_log_representation : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.homog_poly_degree := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.prime_factor_log_bound P hP).2 n.cast_nonneg
  have hH (α : σ) : probabilistic_independence_bounds.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.homog_poly_degree) :=
    (entropy_bound_two_systems_holds _ Z E E' p p' hE h_k_exists hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left nonvanishing_log_representation hp))
  have h := dist_bound_via_kronecker (S.minkowski_axiom P hP) E E' a hE.1 h_k_exists.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [siegel_lemma_data_multivariate_polynomial_homogeneous.def_lambda_bound, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z : ℝ, 4 * (x * y) * z = y * (4 * x * z) by
    intros; ring]
  gcongr
  exact hH α

def isometry_property_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.prime_count_in_range → uniform_random_variable (fun ω α => E α ω) →
    dist (S.construct_jacket_instance P E a) (S.construct_jacket_instance P E b) = sqrt_bilinear_difference_lattice_approximation S a b ∧ norm_from_origin (S.construct_jacket_instance P E a) = sqrt_bilinear_difference_lattice_approximation S a 0 ∧
      inner_product_form (S.construct_jacket_instance P E a) (S.construct_jacket_instance P E b) = bilinear_form_sum_lattice_approximation S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

section zeta_distance_bilinear_bounds

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem bilinear_expansion_lattice_approximation (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (u v : σ × Fin n → ℝ) :
    bilinear_form_sum_lattice_approximation S (fun x => u x - v x) (fun x => u x - v x) =
      bilinear_form_sum_lattice_approximation S u u - bilinear_form_sum_lattice_approximation S u v - bilinear_form_sum_lattice_approximation S v u + bilinear_form_sum_lattice_approximation S v v := by
  simp only [bilinear_form_sum_lattice_approximation, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem bilinear_upper_bound_lattice_approximation (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (c : σ × Fin n → ℝ) :
    bilinear_form_sum_lattice_approximation S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.kappa_nonneg
  simp only [bilinear_form_sum_lattice_approximation, inner_product_of_up_maps_formula, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j) * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n * S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring

end zeta_distance_bilinear_bounds

theorem isometry_property_proved : isometry_property_prop := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v : σ × Fin n → ℝ≥0) : inner_product_form (S.construct_jacket_instance P E u) (S.construct_jacket_instance P E v) =
      bilinear_form_sum_lattice_approximation S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    (S.minkowski_axiom P hP).gram E u v hU
  have h_red (u : σ × Fin n → ℝ≥0) : norm_from_origin (S.construct_jacket_instance P E u) ^ 2 =
      bilinear_form_sum_lattice_approximation S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    rw [← hip, normed_smul_metric_space.inner_product_form, dist_self]
    ring
  have hdist : dist (S.construct_jacket_instance P E a) (S.construct_jacket_instance P E b) ^ 2 =
      bilinear_form_sum_lattice_approximation S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [bilinear_expansion_lattice_approximation, ← hip, ← hip, ← hip, ← hip, normed_smul_metric_space.inner_product_form, normed_smul_metric_space.inner_product_form, normed_smul_metric_space.inner_product_form, normed_smul_metric_space.inner_product_form,
      dist_self, dist_self, dist_comm (S.construct_jacket_instance P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [sqrt_bilinear_difference_lattice_approximation, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [sqrt_bilinear_difference_lattice_approximation, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← h_red]
    exact (Real.sqrt_sq dist_nonneg).symm

def bilinear_cauchy_schwarz_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    sqrt_bilinear_difference_lattice_approximation S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

theorem bilinear_cauchy_schwarz_proved : bilinear_cauchy_schwarz_prop := by
  intro A d n S σ _ _ a b
  have := S.kappa_nonneg
  rw [sqrt_bilinear_difference_lattice_approximation, Real.sq_sqrt']
  exact max_le (bilinear_upper_bound_lattice_approximation S _) (by positivity)

def pairwise_weighted_sum_property : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), galois_action_compat S (fun P E => S.construct_jacket_instance P E a) ∧
      galois_action_compat S fun P E => S.greedy_basis_prop P E a

theorem pairwise_weighted_sum_property_proof : pairwise_weighted_sum_property := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.minkowski_axiom P hP).r_equivariance_under_sl2z E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.r_equivariance_under_sl2z E a g hU

end multivariate_polynomial_homogeneous.lattice_approximation
