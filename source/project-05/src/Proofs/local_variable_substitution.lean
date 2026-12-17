module
public import Proofs.local_galois_implications
public import Proofs.witt_vector_valuation_rename

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
namespace loc_prop_h
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core

theorem aeval_substitution_lemma_local_variable_substitution {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (mv_eval_with_integer_and_ring_vars c (X : ι → MvPolynomial ι ℤ) F) = mv_eval_with_integer_and_ring_vars c x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [mv_eval_with_integer_and_ring_vars]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F v hF =>
    rw [map_mul, map_mul, map_mul, hF]
    rcases v with g | l <;> simp [mv_eval_with_integer_and_ring_vars]

theorem local_uniform_bound_transfer (hG : global_witt_condition) (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (hn : 0 < n)
    (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (K : ℝ)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] [CharP Ω p]
      (x : tree_truncation_data p (σ ⊕ ν) Ω), (aeval x D).coeff 0 ≠ 0 →
      ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 K, ∃ y : tree_truncation_data p ζ Ω,
        (∀ w, aeval x D * y w = aeval x (b w)) ∧
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev _ _ y R) :
    ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 K, coefficient_identity_mod_p p n D b i Q₀ R := by
  classical
  let A := computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n
  let Ω := AlgebraicClosure (FractionRing A)
  let j : A →ₐ[entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω :=
    (IsScalarTower.toAlgHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (FractionRing A) Ω).comp
      (IsScalarTower.toAlgHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A (FractionRing A))
  have hj : Function.Injective j := fun a b hab =>
    IsFractionRing.injective A (FractionRing A) ((algebraMap (FractionRing A) Ω).injective hab)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective p
  by_cases hD : (aeval (tree_truncation_data.map j.toRingHom (teichm_ller_lift p _ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) D).coeff 0 = 0
  · exact ⟨0, zero_mem _, hG p n D b i Q₀ 0 Ω j 0 hn hj (Or.inl hD)⟩
  · obtain ⟨R, hR, y, hy, hq⟩ := h Ω _ hD
    exact ⟨R, hR, hG p n D b i Q₀ R Ω j y hn hj (Or.inr ⟨hy, hq⟩)⟩


theorem ev_rename_eq {p : ℕ} [Fact p.Prime] {K ι κ : Type} [CommRing K] {dep : ι → ℕ} {h_dep : κ → ℕ} {S : Type}
    [CommRing S] [Algebra K S] (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (z : tree_truncation_data p ι S) (Q : computable_with_exp_bound K h_dep) :
    ev K dep z (rename (witt_filtration_valuation_bound.reindex_dependency_map φ h) Q) = ev K h_dep (fun k => z (φ k)) Q := by
  rw [ev, ev, aeval_rename]
  rfl

abbrev error_correction_log_power_decay_bounds (σ φ : Type) (M : Option φ → ℕ) : Type := (Σ f : Option φ, Fin (M f)) ⊕ (σ ⊕ Unit)

section Data
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)

def variable_as_unit : γ ⊕ (σ ⊕ local_state_type ν ζ φ δ) := .inr (.inr (.inr (.inl ())))

def product_polynomial_local_variable_substitution : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ := ∏ f, D' f ^ (N f + 1)

def reduce_b_x : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ := X variable_as_unit * product_polynomial_local_variable_substitution D' N

open Classical in
def reduce_a_x (f : Option φ) : error_correction_log_power_decay_bounds σ φ M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ :=
  Sum.elim (fun s => if s.1 = f then X variable_as_unit * b' s.1 s.2 * D' s.1 * ∏ f' ∈ Finset.univ.erase s.1, D' f' ^ (N f' + 1) else 0)
    fun _ => 0

def loc_aux_poly_for_sigma : error_correction_log_power_decay_bounds σ φ M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun l => reduce_b_x D' N * X (.inr (.inl l))) fun _ => product_polynomial_local_variable_substitution D' N)

end Data

section subalgebra_extension_existence
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (c : γ → ℤ)

theorem loc_eval_product_factorization {S : Type} [CommRing S] (x : σ ⊕ local_state_type ν ζ φ δ → S) :
    mv_eval_with_integer_and_ring_vars c x (reduce_b_x D' N) = x (.inr (.inr (.inl ()))) * ∏ f, mv_eval_with_integer_and_ring_vars c x (D' f) ^ (N f + 1) := by
  simp only [reduce_b_x, product_polynomial_local_variable_substitution, variable_as_unit, mv_eval_with_integer_and_ring_vars, map_mul, map_prod, map_pow, eval₂Hom_X', Sum.elim_inr]

theorem loc_coeff_zero_nonvanishing {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] [IsDomain Ω] (x : tree_truncation_data p (σ ⊕ local_state_type ν ζ φ δ) Ω)
    (h : (mv_eval_with_integer_and_ring_vars c x (reduce_b_x D' N)).coeff 0 ≠ 0) :
    (x (.inr (.inr (.inl ())))).coeff 0 ≠ 0 ∧ ∀ f, (mv_eval_with_integer_and_ring_vars c x (D' f)).coeff 0 ≠ 0 := by
  have key : ∀ a : WittVector p Ω, a.coeff 0 = WittVector.constantCoeff a := fun _ => rfl
  rw [loc_eval_product_factorization, key, map_mul, map_prod] at h
  refine ⟨by rw [key]; exact left_ne_zero_of_mul h, fun f => ?_⟩
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) f (Finset.mem_univ f)
  rw [map_pow] at h2
  rw [key]
  exact ne_zero_pow (Nat.succ_ne_zero _) h2

theorem loc_main_existence_option (hG : global_witt_condition) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) (f : Option φ)
    (Q₀ : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (K : ℝ)
    (hprime : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] [CharP Ω p]
      (x : tree_truncation_data p (σ ⊕ local_state_type ν ζ φ δ) Ω) (r : tree_truncation_data p (Fin (M f)) Ω),
      (mv_eval_with_integer_and_ring_vars c x (D' f)).coeff 0 ≠ 0 → (∀ a, mv_eval_with_integer_and_ring_vars c x (D' f) ^ N f * r a = mv_eval_with_integer_and_ring_vars c x (b' f a)) →
      ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin (M f) => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 K,
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (build_triple f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R') :
    ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : error_correction_log_power_decay_bounds σ φ M => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 K,
      coefficient_identity_mod_p p n (mv_eval_with_integer_and_ring_vars c X (reduce_b_x D' N)) (fun w => mv_eval_with_integer_and_ring_vars c X (reduce_a_x D' N M b' f w)) (.inr (.inr (f, .inr (.inr 1)))) Q₀ R := by
  classical
  refine local_uniform_bound_transfer hG p n hn _ _ _ Q₀ K ?_
  intro Ω _ _ _ _ x hx
  rw [aeval_substitution_lemma_local_variable_substitution] at hx
  obtain ⟨-, hd⟩ := loc_coeff_zero_nonvanishing D' N c x hx
  have hu : ∀ g, IsUnit (mv_eval_with_integer_and_ring_vars c x (D' g)) := fun g => WittVector.isUnit_of_coeff_zero_ne_zero _ (hd g)
  let r : ∀ g, Fin (M g) → WittVector p Ω := fun g a => Ring.inverse (mv_eval_with_integer_and_ring_vars c x (D' g)) ^ N g * mv_eval_with_integer_and_ring_vars c x (b' g a)
  have hr : ∀ g a, mv_eval_with_integer_and_ring_vars c x (D' g) ^ N g * r g a = mv_eval_with_integer_and_ring_vars c x (b' g a) := fun g a => by
    simp only [r]
    rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (hu g), one_pow, one_mul]
  obtain ⟨R', hR', hq⟩ := hprime Ω x (r f) (hd f) (hr f)
  refine ⟨rename (witt_filtration_valuation_bound.reindex_dependency_map (fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : error_correction_log_power_decay_bounds σ φ M)) fun _ => rfl) R',
    witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (φ := fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : error_correction_log_power_decay_bounds σ φ M)) (fun _ => rfl) hR', Sum.elim (fun s => if s.1 = f then r s.1 s.2 else 0) 0, ?_, ?_⟩
  · rintro (⟨g, a⟩ | w)
    · simp only [aeval_substitution_lemma_local_variable_substitution, reduce_a_x, Sum.elim_inl]
      split_ifs with hg
      · subst hg
        rw [map_mul, map_mul, map_mul, map_prod, loc_eval_product_factorization, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
        have h1 := hr g a
        simp only [mv_eval_with_integer_and_ring_vars] at h1
        simp only [mv_eval_with_integer_and_ring_vars, eval₂Hom_X', variable_as_unit, Sum.elim_inr, map_pow]
        rw [← h1]
        ring
      · simp
    · simp [reduce_a_x]
  · rw [ev_rename_eq, hq]
    have e : (fun a => (Sum.elim (fun s : Σ g, Fin (M g) => if s.1 = f then r s.1 s.2 else 0) 0
        (Sum.inl ⟨f, a⟩ : error_correction_log_power_decay_bounds σ φ M) : WittVector p Ω)) = r f := by
      funext a
      simp
    rw [e]
    rfl

theorem loc_main_existence_sigma (hG : global_witt_condition) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (Q₀ : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (k : ℝ) (hQ : Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) :
    ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : error_correction_log_power_decay_bounds σ φ M => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k + 1),
      coefficient_identity_mod_p p n (mv_eval_with_integer_and_ring_vars c X (reduce_b_x D' N)) (fun w => mv_eval_with_integer_and_ring_vars c X (loc_aux_poly_for_sigma D' N M w)) (.inr (.inl ())) Q₀ R := by
  classical
  refine local_uniform_bound_transfer hG p n hn _ _ _ Q₀ (k + 1) ?_
  intro Ω _ _ _ _ x hx
  rw [aeval_substitution_lemma_local_variable_substitution] at hx
  obtain ⟨hu0, -⟩ := loc_coeff_zero_nonvanishing D' N c x hx
  have hu := WittVector.isUnit_of_coeff_zero_ne_zero _ hu0
  let v : tree_node_tree_pullback_submodule fun _ : error_correction_log_power_decay_bounds σ φ M => n := ⟨(Sum.inr (Sum.inr ()), 0), hn⟩
  refine ⟨rename (witt_filtration_valuation_bound.reindex_dependency_map (fun l : σ => (Sum.inr (Sum.inl l) : error_correction_log_power_decay_bounds σ φ M)) fun _ => rfl) Q₀ *
    X v ^ p ^ (n - 1), ?_,
    Sum.elim 0 (Sum.elim (fun l => x (.inl l)) fun _ => Ring.inverse (x (.inr (.inr (.inl ()))))), ?_, ?_⟩
  · have e : ((p ^ (n - 1) : ℕ) : ℝ) * ((1 : error_correction_log_power_decay_bounds σ φ M → ℝ) v.1.1 * monomial_weight p v) = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      simp only [monomial_weight, v, Pi.one_apply, one_mul, Nat.cast_pow]
      field_simp
      simp only [Nat.add_sub_cancel]
      ring
    have h1 : rename (witt_filtration_valuation_bound.reindex_dependency_map (fun l : σ => (Sum.inr (Sum.inl l) : error_correction_log_power_decay_bounds σ φ M)) fun _ => rfl) Q₀ ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : error_correction_log_power_decay_bounds σ φ M => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
      witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (φ := fun l : σ => (Sum.inr (Sum.inl l) : error_correction_log_power_decay_bounds σ φ M)) (fun _ => rfl) hQ
    have h2 : (X v ^ p ^ (n - 1) : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : error_correction_log_power_decay_bounds σ φ M => n) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : error_correction_log_power_decay_bounds σ φ M => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((p ^ (n - 1) : ℕ) : ℝ) * ((1 : error_correction_log_power_decay_bounds σ φ M → ℝ) v.1.1 * monomial_weight p v)) :=
      witt_filtration_valuation_bound.weight_eq_subset_weight_le (witt_filtration_valuation_bound.witt_vector_power_in_valuation_set v (p ^ (n - 1)))
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2
    rwa [e] at h
  · rintro (s | l | w)
    · simp [loc_aux_poly_for_sigma]
    · simp only [loc_aux_poly_for_sigma, Sum.elim_inr, Sum.elim_inl, aeval_substitution_lemma_local_variable_substitution, map_mul]
      simp [mv_eval_with_integer_and_ring_vars]
    · simp only [loc_aux_poly_for_sigma, Sum.elim_inr]
      rw [aeval_substitution_lemma_local_variable_substitution, aeval_substitution_lemma_local_variable_substitution, loc_eval_product_factorization, product_polynomial_local_variable_substitution, map_prod]
      simp only [map_pow]
      rw [mul_comm (x _), mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · have hinv : (x (.inr (.inr (.inl ())))).coeff 0 * (Ring.inverse (x (.inr (.inr (.inl ()))))).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.mul_inverse_cancel _ hu, WittVector.one_coeff_zero]
    rw [map_mul, map_pow, ev_rename_eq, ev_X_eq_coeff]
    simp only [v, Sum.elim_inr, Sum.elim_inl]
    rw [← mul_assoc, mul_comm (_ ^ _), mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

end subalgebra_extension_existence

section algebraic_independence_valuation_equivalence
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (c : γ → ℤ)
  (t : σ ⊕ local_state_type ν ζ φ δ → ℚ)

open Classical in
theorem loc_ratio_option (hu : t (.inr (.inr (.inl ()))) = 1) (hD : ∀ f, mv_eval_with_integer_and_ring_vars c t (D' f) ≠ 0) (f : Option φ)
    (s : Σ g, Fin (M g)) : mv_eval_with_integer_and_ring_vars c t (reduce_a_x D' N M b' f (.inl s)) / mv_eval_with_integer_and_ring_vars c t (reduce_b_x D' N) =
      if s.1 = f then mv_eval_with_integer_and_ring_vars c t (b' s.1 s.2) / mv_eval_with_integer_and_ring_vars c t (D' s.1) ^ N s.1 else 0 := by
  classical
  simp only [reduce_a_x, Sum.elim_inl]
  split_ifs with h
  · rw [loc_eval_product_factorization, hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
    simp only [map_mul, map_prod, map_pow, mv_eval_with_integer_and_ring_vars, eval₂Hom_X', variable_as_unit, Sum.elim_inr, hu]
    have h1 : ∏ f' ∈ Finset.univ.erase s.1, (eval₂Hom (Int.castRingHom ℚ) (Sum.elim (fun g => (c g : ℚ)) t)) (D' f') ^ (N f' + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' _ => pow_ne_zero _ (hD f')
    have h2 := hD s.1
    simp only [mv_eval_with_integer_and_ring_vars] at h2
    field_simp
    ring
  · simp

theorem loc_ratio_sigma_inl (hd : mv_eval_with_integer_and_ring_vars c t (reduce_b_x D' N) ≠ 0) (l : σ) :
    mv_eval_with_integer_and_ring_vars c t (loc_aux_poly_for_sigma D' N M (.inr (.inl l))) / mv_eval_with_integer_and_ring_vars c t (reduce_b_x D' N) = t (.inl l) := by
  simp only [loc_aux_poly_for_sigma, Sum.elim_inr, Sum.elim_inl, map_mul]
  rw [mul_div_right_comm, div_self hd, one_mul]
  simp [mv_eval_with_integer_and_ring_vars]

theorem loc_ratio_sigma_inr_inr (hu : t (.inr (.inr (.inl ()))) = 1) (hd : mv_eval_with_integer_and_ring_vars c t (reduce_b_x D' N) ≠ 0) :
    mv_eval_with_integer_and_ring_vars c t (loc_aux_poly_for_sigma D' N M (.inr (.inr ()))) / mv_eval_with_integer_and_ring_vars c t (reduce_b_x D' N) = 1 := by
  have e : mv_eval_with_integer_and_ring_vars c t (reduce_b_x D' N) = mv_eval_with_integer_and_ring_vars c t (product_polynomial_local_variable_substitution D' N) := by
    rw [reduce_b_x, map_mul]
    simp [mv_eval_with_integer_and_ring_vars, variable_as_unit, hu]
  simp only [loc_aux_poly_for_sigma, Sum.elim_inr]
  rw [e] at hd ⊢
  exact div_self hd

end algebraic_independence_valuation_equivalence

theorem norm_set_monotone_root_height_bounds_3 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Q : computable_with_exp_bound K dep} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω a) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω b :=
  fun _ hm => le_trans (h hm) hab

theorem loc_degree_bound_monotone {ι : Type} {k k' Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hk : k ≤ k') (h : height_bound_algebraic_independence k Q J F) :
    height_bound_algebraic_independence k' Q J F := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.trans hk, h2⟩

theorem loc_log_exp_bound {a J Q : ℝ} (hQ : 0 < Q) (h : Q * Real.log (max 1 a) ≤ J) : a ≤ Real.exp (J / Q) := by
  have h1 : Real.log (max 1 a) ≤ J / Q := by rw [le_div_iff₀ hQ]; linarith
  calc a ≤ max 1 a := le_max_right _ _
    _ = Real.exp (Real.log (max 1 a)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 h1

end loc_prop_h

open loc_prop_h entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core in
theorem loc_main_theorem : loc_prop_h := by
  classical
  intro h_degree_bound_17 h_applied_lemma evaluate_at_onepoint limit_of_frobenius_twists symplectic_faithful quad_bound h_intro_var_37 δ n hn
  obtain ⟨combined_param, hermitian_matrix_eq⟩ := h_applied_lemma δ n
  refine ⟨δ * (δ + 1) ^ 4 * (combined_param + 1), ?_⟩
  intro γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinite_place_coefficient_data k hk zero_le_w_mul_d h_last_intro_2
  have hC : ∀ f : Option φ, ∃ (D' : MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ) (M N : ℕ)
      (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ), local_solvability_property (extend_polynomial_system 𝒜 δ f) (combined_param * infinite_place_coefficient_data) (degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k) D' N b :=
    fun f => h_degree_bound_17 _ _ _ (extend_polynomial_system 𝒜 δ f) _ _ (𝒜.monic.1.map _) fun i => (𝒜.monic.2 _ i).map _
  choose D' M N b' h_analytic_at_6 using hC
  have hk₂ : 0 < degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k := Nat.succ_pos _
  have factorization_eq_2 := fun g : φ => evaluate_at_onepoint γ σ ν η ζ φ 𝒜 δ k (combined_param * infinite_place_coefficient_data) (degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k) (M (some g)) (N (some g)) g
    (D' (some g)) (b' (some g)) hk₂ (h_analytic_at_6 (some g))
  choose lift_upper_half_plane hF using factorization_eq_2
  obtain ⟨equiv_via_e6, hI⟩ := limit_of_frobenius_twists γ σ ν η ζ φ 𝒜 δ k (combined_param * infinite_place_coefficient_data) (degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k) (M none) (N none) (D' none) (b' none) hk₂
    (h_analytic_at_6 none)
  let eval_map_3 : Option (Option φ) → error_correction_log_power_decay_bounds σ φ M → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ := fun o =>
    o.elim (reduce_a_x D' N M b' none) fun o' => o'.elim (loc_aux_poly_for_sigma D' N M) fun g => reduce_a_x D' N M b' (some g)
  let admissible_data_fn : Option (Option φ) → local_state_type ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  let bounded_monomial_polynomials : Option (Option (Option φ) × error_correction_log_power_decay_bounds σ φ M) → MvPolynomial (γ ⊕ (σ ⊕ local_state_type ν ζ φ δ)) ℤ := fun o =>
    o.elim (reduce_b_x D' N) fun w => eval_map_3 w.1 w.2
  choose cod_restrict_ring_hom hS using fun i => quad_bound γ (σ ⊕ local_state_type ν ζ φ δ) (bounded_monomial_polynomials i)
  set k' := 2 * k + 2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 + ∑ g, lift_upper_half_plane g + equiv_via_e6 + ∑ i, cod_restrict_ring_hom i with hk'
  have h_norm_ne_zero : ∀ g, lift_upper_half_plane g ≤ k' := fun g => by
    have := Finset.single_le_sum (f := lift_upper_half_plane) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g); omega
  have h_local_property : ∀ i, cod_restrict_ring_hom i ≤ k' := fun i => by
    have := Finset.single_le_sum (f := cod_restrict_ring_hom) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  obtain ⟨κ, hκ⟩ := h_intro_var_37 σ (local_state_type ν ζ φ δ) (error_correction_log_power_decay_bounds σ φ M) (Option φ) n k' hn (by omega)
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₀', Q', h_extra_32⟩ := hκ m
  choose h_poly_bound polynomial_power_commutator_bounds hS' using fun i => hS i Q'
  refine ⟨J₀' + 2 * k + 2 * Q' * equiv_via_e6 + 1 + ∑ i, h_poly_bound i, 2 * Q' * equiv_via_e6 + 1 + ∑ i, polynomial_power_commutator_bounds i, ?_⟩
  intro J c t matrix_entries_in_subalgebra_galois_analytic_approximation left_kernel_of_one_minus_eps hc minimal_bound_result h_log_height_bound_3 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ h_extra_56 hWs h_weight_bound_3 h_threshold_pos hbv hPs h_product_factorization eval_degree_bound hyv evaluation_degree_bound_weighted_homogeneity_evaluation_integral
    cl_plus_aj_bound group_convolution_form
  set good_bound_structure_approximation_hypotheses_valuation_definiti : ℝ := ((2 * Q' * equiv_via_e6 + 1 + ∑ i, polynomial_power_commutator_bounds i : ℕ) : ℝ) with valuation_bound_def
  have hJ' := left_kernel_of_one_minus_eps
  push_cast at hJ'
  have witness_not_subset : 0 ≤ ∑ i, (h_poly_bound i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_s_q_le_eta : 0 ≤ ∑ i, (polynomial_power_commutator_bounds i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_deriv_ne_zero : (0 : ℝ) ≤ Q' * equiv_via_e6 := by positivity
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h_q_plus_one_bound : 1 ≤ good_bound_structure_approximation_hypotheses_valuation_definiti := by rw [valuation_bound_def]; push_cast; linarith
  have q_pos_2 : 0 < good_bound_structure_approximation_hypotheses_valuation_definiti := by linarith
  have ring_equiv_mul_div_identity : ∀ z : ℤ, 0 ≤ negation_vector z := fun z => Real.log_nonneg (le_max_left _ _)
  have h_extra_13 : ∀ g, negation_vector (c g) ≤ J := fun g => le_trans (le_mul_of_one_le_left (ring_equiv_mul_div_identity _) h_q_plus_one_bound) (hc g)
  have h_q_lt_two_pow : ∀ i, (polynomial_power_commutator_bounds i : ℝ) ≤ good_bound_structure_approximation_hypotheses_valuation_definiti := fun i => by
    rw [valuation_bound_def]
    exact_mod_cast (by have := Finset.single_le_sum (f := polynomial_power_commutator_bounds) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega)
  have h_smooth_perturbation : ∀ i, (h_poly_bound i : ℝ) ≤ J := fun i => by
    have := Finset.single_le_sum (f := fun i => (h_poly_bound i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have imag_lower_bound : ∀ i g, (polynomial_power_commutator_bounds i : ℝ) * negation_vector (c g) ≤ J := fun i g => (mul_le_mul_of_nonneg_right (h_q_lt_two_pow i) (ring_equiv_mul_div_identity _)).trans (hc g)
  have h_bound_41 : good_system_conditions 𝒜 δ k J c t L ϑ := ⟨⟨zero_le_w_mul_d, h_last_intro_2⟩, ⟨hJ1, h_extra_13, h_log_height_bound_3⟩, ⟨minimal_bound_result, hD0, hsep⟩, ⟨h_extra_56, hWs, h_weight_bound_3, h_threshold_pos⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w h_bound_41
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      h_product_factorization) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact eval_degree_bound q hq')
  choose main_existence_conjecture_p_adic_valuation_galois_2 h_log_height_4 h_second_5 h_base_change_eq h_ratios using hY
  set h := J / good_bound_structure_approximation_hypotheses_valuation_definiti with hh
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := div_nonneg j_squared_eq_neg_one q_pos_2.le
  obtain ⟨index_pair_type_sieve_bilinear_intersection_axioms, second_component, h_intersection_axiom, obtain_fourth, loc_log_exp_bound_2⟩ := hI J c t L ϑ τ h h_bound_41 height_bound_with_discriminant_height_and_lattice_definitions (fun i => loc_log_exp_bound q_pos_2 (hyv i))
    (fun i => loc_log_exp_bound q_pos_2 (evaluation_degree_bound_weighted_homogeneity_evaluation_integral i))
  let t' : σ ⊕ local_state_type ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim index_pair_type_sieve_bilinear_intersection_axioms main_existence_conjecture_p_adic_valuation_galois_2 s.2))
  have h_t_prime_order_one : t' ∘ sum_map_inl_x = t := by funext l; rcases l with l | l <;> rfl
  have h_delta_poly_bound : ∀ f, mv_eval_with_integer_and_ring_vars c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (loc_log_exp_bound_2 t' h_t_prime_order_one fun _ => rfl).1
    | some g => exact (h_ratios g t' h_t_prime_order_one fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) ≠ 0 := by
    rw [loc_eval_product_factorization, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (h_delta_poly_bound f)
  have w_pos_4 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at h_threshold_pos
      simp [eval_mod_p] at h_threshold_pos
    · exact h0
  have degree_le_x : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine h_extra_32 J t' (mv_eval_with_integer_and_ring_vars c X (reduce_b_x D' N)) (fun o w => mv_eval_with_integer_and_ring_vars c X (eval_map_3 o w)) admissible_data_fn
    (fun q => if q ∈ Ps then some (cls q) else none) matrix_entries_in_subalgebra_galois_analytic_approximation ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (h_log_height_bound_3 (.inl l)).trans (mul_le_mul_of_nonneg_right degree_le_x j_squared_eq_neg_one)
    · exact (h_log_height_bound_3 (.inr l)).trans (mul_le_mul_of_nonneg_right degree_le_x j_squared_eq_neg_one)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (second_component v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : equiv_via_e6 ≤ k')) j_squared_eq_neg_one)
    · exact (h_log_height_4 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_norm_ne_zero g) j_squared_eq_neg_one)
  · exact loc_degree_bound_monotone (h_local_property none) (hS' none J c (h_smooth_perturbation _) (imag_lower_bound _))
  · intro o w'
    exact loc_degree_bound_monotone (h_local_property (some (o, w'))) (hS' (some (o, w')) J c (h_smooth_perturbation _) (imag_lower_bound _))
  · rw [aeval_substitution_lemma_local_variable_substitution]
    exact hden
  · rintro (_ | _ | g)
    · exact h_intersection_axiom
    · exact one_ne_zero
    · exact h_second_5 g
  · intro q w'
    rw [aeval_substitution_lemma_local_variable_substitution, aeval_substitution_lemma_local_variable_substitution]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' (reduce_a_x D' N M b' (some (cls q)) (.inl s)) / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N))
        rw [loc_ratio_option D' N M b' c t' hu h_delta_poly_bound]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_ratios (cls q) t' h_t_prime_order_one fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' (loc_aux_poly_for_sigma D' N M (.inr (.inl l))) / _)
        rw [loc_ratio_sigma_inl D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (mv_eval_with_integer_and_ring_vars c t' (loc_aux_poly_for_sigma D' N M (.inr (.inr ()))) / _)
        rw [loc_ratio_sigma_inr_inr D' N M c t' hu hden]
        simp
  · have h_val_bound_2 : 2 * ((Q' : ℝ) * equiv_via_e6) ≤ good_bound_structure_approximation_hypotheses_valuation_definiti := by rw [valuation_bound_def]; push_cast; linarith
    have e2 : h * good_bound_structure_approximation_hypotheses_valuation_definiti = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (equiv_via_e6 * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left h_val_bound_2 height_bound_with_discriminant_height_and_lattice_definitions]
    intro w'
    rw [aeval_substitution_lemma_local_variable_substitution, aeval_substitution_lemma_local_variable_substitution]
    have hbound : |((mv_eval_with_integer_and_ring_vars c t' (eval_map_3 none w') / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) : ℚ) : ℝ)| ≤ Real.exp (equiv_via_e6 * (h + 1)) := by
      rcases w' with s | l
      · show |((mv_eval_with_integer_and_ring_vars c t' (reduce_a_x D' N M b' none (.inl   s)) / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) : ℚ) : ℝ)| ≤ _
        rw [loc_ratio_option D' N M b' c t' hu h_delta_poly_bound]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (loc_log_exp_bound_2 t' h_t_prime_order_one fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((mv_eval_with_integer_and_ring_vars c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((mv_eval_with_integer_and_ring_vars c t' (eval_map_3 none w')      / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) : ℚ) : ℝ)| ≤ Real.exp (equiv_via_e6 * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((mv_eval_with_integer_and_ring_vars c t'          (eval_map_3 none w') / mv_eval_with_integer_and_ring_vars c t' (reduce_b_x D' N) : ℚ) : ℝ)|)
        ≤ Q' * (equiv_via_e6 * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (equiv_via_e6 * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (admissible_data_fn (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (main_existence_conjecture_p_adic_valuation_galois_2 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have log_height_bound : ∀ q ∈ Ps, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝒜.evaluate_be_over_D c t ϑ (cls q)) - 1 -
        if 𝒜.holds_scheme_height_bounds (cls q) then ((δ * (δ + 1) ^ 4 * (combined_param + 1) : ℕ) : ℝ) * (infinite_place_coefficient_data + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (main_existence_conjecture_p_adic_valuation_galois_2 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := h_base_change_eq (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (auxiliary_degree_bound_local_embedding_approximation δ (𝒜.holds_scheme_height_bounds (cls q)) : ℝ) * (((combined_param * infinite_place_coefficient_data : ℕ) : ℝ) + 1) ≤
          if 𝒜.holds_scheme_height_bounds (cls q) then ((δ * (δ + 1) ^ 4 * (combined_param + 1) : ℕ) : ℝ) * (infinite_place_coefficient_data + 1) else 0 := by
        unfold auxiliary_degree_bound_local_embedding_approximation
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ combined_param := Nat.cast_nonneg _
          have h_nonneg_expression : (0 : ℝ) ≤ infinite_place_coefficient_data := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd h_nonneg_expression]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum log_height_bound
    have h_norm_pos_4 : 0 < ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have h_decomp_12 : 0 < |(index_pair_type_sieve_bilinear_intersection_axioms (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast h_intersection_axiom)
    have nonvanishing_log_representation : Real.log |(index_pair_type_sieve_bilinear_intersection_axioms (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.evaluate_be_over_D c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero h_norm_pos_4.ne']
      exact Real.log_le_log h_decomp_12 obtain_fourth
    have linear_le_tower : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have transfer_prop_a : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have h_left_kernel_6 : 2 * (k : ℝ) ≤ J := by linarith
    have log_height_division_bound : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left j_squared_eq_neg_one (by positivity) transfer_prop_a
    have half_r_s_eq : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((index_pair_type_sieve_bilinear_intersection_axioms (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right degree_le_x j_squared_eq_neg_one)
  · intro p _ hp h_mem_filter_snd
    obtain ⟨Q₀, R, h_log_height_nonneg_2, h_top_le_preimage, hR⟩ := group_convolution_form p (by omega) h_mem_filter_snd
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] [CharP Ω p]
        (x : tree_truncation_data p (σ ⊕ local_state_type ν ζ φ δ) Ω) (r : tree_truncation_data p (Fin (M f)) Ω), (mv_eval_with_integer_and_ring_vars c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, mv_eval_with_integer_and_ring_vars c x (D' f) ^ N f * r a = mv_eval_with_integer_and_ring_vars c x (b' f a)) →
        ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin (M f) => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (build_triple f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => hermitian_matrix_eq γ σ ν η ζ φ 𝒜 infinite_place_coefficient_data k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn w_pos_4 (fun i => h_last_intro_2 _ i) (h_analytic_at_6 f) minimal_bound_result (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have aeval_gen_zero : ∀ o : Option (Option φ), ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : error_correction_log_power_decay_bounds σ φ M => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k' : ℝ),
        coefficient_identity_mod_p p n (mv_eval_with_integer_and_ring_vars c X (reduce_b_x D' N)) (fun w => mv_eval_with_integer_and_ring_vars c X (eval_map_3 o w)) (admissible_data_fn o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := loc_main_existence_option D' N M b' c symplectic_faithful n hn none Q₀ _ (hprime none)
        exact ⟨R', norm_set_monotone_root_height_bounds_3 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := loc_main_existence_sigma D' N M c symplectic_faithful n hn Q₀ k h_top_le_preimage
        exact ⟨R', norm_set_monotone_root_height_bounds_3 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := loc_main_existence_option D' N M b' c symplectic_faithful n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', norm_set_monotone_root_height_bounds_3 hK1 h1, h2⟩
    choose h_choose_3 witness_pair using aeval_gen_zero
    exact ⟨Q₀, h_choose_3, h_log_height_nonneg_2, norm_set_monotone_root_height_bounds_3 degree_le_x h_top_le_preimage, witness_pair⟩

end bounded_height_framework.height_bound_implications.Loc
