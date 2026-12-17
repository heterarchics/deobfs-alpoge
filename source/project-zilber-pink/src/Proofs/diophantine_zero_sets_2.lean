import Proofs.analytic_path_existence

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.N
open Matrix Complex Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt MvPolynomial
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.noetherian_fiberwise_analysis (root_of_unity_map linear_combination_of_evaluations Germ main_subspace_theorem_statement)
open almost_complex_lattice_automorphic.N.analytic_path_existence (polynomial_function_subalgebra scaled_y0)
open almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue (h_lift_zmod)

section
variable {A W Φ : Type} (ε : ℝ) (H : Φ → ℝ → A → W → Prop) (Res : Φ → A → W → Prop)
def nat_le_mul_bound (𝔊 : Set (A × W)) : Prop := ∃ C : ℝ, ∀ (f : Φ) (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T →
  (∀ p ∈ S, (p, v p) ∈ 𝔊 ∧ H f T p (v p)) → C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res f p (v p')
variable {ε H Res}
theorem nat_le_mul_bound.diophantine_union {n : Type} [Fintype n] {𝔊 : n → Set (A × W)} (h : ∀ i, nat_le_mul_bound ε H Res (𝔊 i)) {h_matrix_set : Set (A × W)}
    (hc : ∀ p ∈ h_matrix_set, ∃ i, p ∈ 𝔊 i) : nat_le_mul_bound ε H Res h_matrix_set := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun f X S v hX hS hcard => ?_⟩
  have a1 : S.card ≤ ∑ i, (S.filter fun p => (p, v p) ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc _ (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have a2 : ∑ i, C i * X ^ ε < ∑ i, ((S.filter fun p => (p, v p) ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast a1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt a2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i f X _ v hX (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩
end

section
variable {X σ κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {φ : X → σ → ℂ}
theorem eval_polynomial_in_ring (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 φ) (P : MvPolynomial σ ℂ) : (fun x => eval (φ x) P) ∈ 𝓡 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact 𝓡.algebraMap_mem c
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact mul_mem hp (h i)
theorem linear_map_preserves_ring [Fintype σ] (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 φ) (A : (σ → ℂ) →ₗ[ℂ] κ → ℂ) : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 fun x => A (φ x) := by
  classical
  simpa only [← A.pi_apply_eq_sum_univ] using h.cluster_set_def fun i => A fun j => if i = j then 1 else 0
theorem coordinate_projection_in_ring (i : σ) : (fun x => x i) ∈ polynomial_function_subalgebra σ := ⟨MvPolynomial.X i, fun _ => eval_X _⟩
variable (𝓡) in
def matrix_entries_are_polynomials_of_degree_le (Q : X → Prop) : Prop := ∃ (L : Type) (_ : Fintype L) (f : X → L → ℂ), is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 f ∧ ∀ x, Q x ↔ ∀ l, f x l = 0
theorem matrix_entries_are_polynomials_of_degree_le.tower_le_prod {Q Q' : X → Prop} (h : matrix_entries_are_polynomials_of_degree_le 𝓡 Q) (h' : matrix_entries_are_polynomials_of_degree_le 𝓡 Q') : matrix_entries_are_polynomials_of_degree_le 𝓡 fun x => Q x ∧ Q' x :=
  let ⟨_, _, f, a, b⟩ := h
  let ⟨_, _, f', a', b'⟩ := h'
  ⟨_, inferInstance, fun x => Sum.elim (f x) (f' x), Sum.rec a a', fun x => (and_congr (b x) (b' x)).trans
    (Sum.forall (p := fun l => Sum.elim (f x) (f' x) l = 0)).symm⟩
theorem matrix_vanishing_zero_set [Fintype κ] {A : X → Matrix κ κ ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) : matrix_entries_are_polynomials_of_degree_le 𝓡 fun x => A x = 0 :=
  ⟨κ × κ, inferInstance, fun x e => A x e.1 e.2, fun e => h e.1 e.2, fun x => Matrix.ext_iff.symm.trans
    (Prod.forall (p := fun e => A x e.1 e.2 = 0)).symm⟩
theorem parametrized_family_preserves_meromorphic_at_point {D : data_bundle_almost_complex_lattice_automorphic} {v : X → sq_matrix D.n ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 v) (x₀ : vec_2 D.n ℝ) : matrix_entries_are_polynomials_of_degree_le 𝓡 fun x => D.good_matrix_predicate (v x) x₀ :=
  (matrix_vanishing_zero_set (((matrix_entrywise_polynomial_growth_bound.const _).mul h).mul (matrix_entrywise_polynomial_growth_bound.const _))).tower_le_prod (matrix_vanishing_zero_set (((matrix_entrywise_polynomial_growth_bound.const _).mul h).mul (matrix_entrywise_polynomial_growth_bound.const _)))
theorem conjugate_preserves_meromorphic {D : data_bundle_almost_complex_lattice_automorphic} {v : X → sq_matrix D.n ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 v) : matrix_entrywise_polynomial_growth_bound 𝓡 fun x => h_lift_zmod (v x) := ((matrix_entrywise_polynomial_growth_bound.const _).mul h.transpose_2).mul (matrix_entrywise_polynomial_growth_bound.const _)
end

variable {K : ℕ} {κ : Type}
def all_entries_in_trivial_subring (x : κ → ℂ) : Prop := ∀ k, x k ∈ (⊥ : Subring ℂ)
def preserves_trivial_subring (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) : Prop := ∀ ζ, all_entries_in_trivial_subring ζ → all_entries_in_trivial_subring (A ζ)
def integer_matrix_to_linear_map (A : κ → Fin K → ℤ) : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ := (Matrix.of fun k j => (A k j : ℂ)).mulVecLin
theorem integer_matrix_linear_map_eq_mulVec (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : integer_matrix_to_linear_map A s = linear_combination_of_evaluations A s := rfl
theorem integer_matrix_preserves_trivial_subring (A : κ → Fin K → ℤ) : preserves_trivial_subring (integer_matrix_to_linear_map A) := fun ζ h k =>
  show ∑ j, (A k j : ℂ) * ζ j ∈ _ from sum_mem fun j _ => mul_mem (intCast_mem _ _) (h j)
theorem pi_single_in_trivial_subring (j : Fin K) : all_entries_in_trivial_subring (Pi.single j 1) := fun i => by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
def Box (c : ℝ) (ζ : Fin K → ℂ) : Prop := ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c

theorem main_parametrized_luftig (h0 : main_subspace_theorem_statement) (δ : ℕ) {ι α : Type} (κ β : Type) [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {F : (Fin K → ℂ) → α → ℂ} {𝔉 : Set (Fin K → ℂ)} {c : ℝ} (box : ∀ ζ ∈ 𝔉, Box c ζ)
    (analytic : ∀ q ∈ closure (root_of_unity_map '' 𝔉), is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt q) F) {respects_quadratic_scaling : (ι → ℂ) → (Fin K → ℂ) → Prop}
    (hR : matrix_entries_are_polynomials_of_degree_le (polynomial_function_subalgebra (ι ⊕ Fin K)) fun x => respects_quadratic_scaling (fun e => x (.inl e)) fun j => x (.inr j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Fin K → ℂ)) (v : (Fin K → ℂ) → ι → ℤ) (f : β → MvPolynomial α ℂ), 1 ≤ T →
      (∀ k, (f k).totalDegree ≤ δ) →
      (∀ p ∈ S, p ∈ 𝔉 ∧ (∀ k, eval (F (root_of_unity_map p)) (f k) = 0) ∧ respects_quadratic_scaling (fun e => v p e) p ∧ ∀ e, |(v p e : ℝ)| ≤ T) →
      (∀ p' ∈ S, ∃ A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ, preserves_trivial_subring A ∧ (∀ j k, ‖A (Pi.single j 1) k‖ ≤ T) ∧
        (∀ s ζ, A s = 0 → respects_quadratic_scaling (fun e => v p' e) ζ → respects_quadratic_scaling (fun e => v p' e) (ζ + s)) ∧
        ∀ p ∈ S, respects_quadratic_scaling (fun e => v p' e) p → ∀ k, ‖A p k‖ ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Germ (fun d ζ => (∀ k, eval (F (root_of_unity_map ζ)) (f k) = 0) ∧ respects_quadratic_scaling d ζ) (v p') p := by
  classical
  obtain ⟨L, _, r, r1, r2⟩ := hR
  choose R hR using r1
  obtain rfl : respects_quadratic_scaling = matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.projection_pair_data R := funext fun d => funext fun ζ => propext ((r2 (Sum.elim d ζ)).trans
    (forall_congr' fun l => Eq.congr_left (hR l _).symm))
  let J : Finset (α →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => δ)
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) ι L κ J β (fun b x => ∏ k, F x k ^ b.1 k) 𝔉 c box
    (fun q hq b => Finset.analyticAt_fun_prod _ fun k _ => AnalyticAt.fun_pow (analytic q hq k) _) ε hε
  refine ⟨C, fun T S v f hT hf hS hA hc => ?_⟩
  have hE : ∀ ζ, (∀ k, eval (F (root_of_unity_map ζ)) (f k) = 0) ↔ matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.bezout_coprime_data (fun (b : J) x => ∏ k, F x k ^ b.1 k)
      (fun k b => (f k).coeff b.1) ζ := fun ζ => forall_congr' fun k => by
    rw [eval_eq', Finset.sum_subset (s₂ := J) (fun b hb => Finset.mem_Iic.2 fun i =>
      ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree _ i)).trans (hf k))
      (fun b _ hb => by rw [notMem_support_iff.1 hb, zero_mul]), ← Finset.sum_coe_sort J]
  simp only [hE] at hS ⊢
  refine hC T S v _ R hT (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l)) hS
    (fun p' hp' => ?_) hc
  obtain ⟨A, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hA p' hp'
  choose B hB using fun k j => Subring.mem_bot.1 (a1 _ (pi_single_in_trivial_subring j) k)
  obtain rfl : A = integer_matrix_to_linear_map B := LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun k => by simpa [integer_matrix_to_linear_map] using (hB k j).symm)
  exact ⟨B, fun k j => by simpa [← hB] using a2 j k, a3, fun p hp h =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 (a_le_t_minus_invR_times_J_with_Q p hp h)⟩

structure parametrization_structure_subalgebra_preservation_and_linear_maps {G : ℕ} {α : Type} (θ : triplet_structure G → α → ℂ) (Λ : (Fin K → ℂ) →ₗ[ℂ] triplet_structure G) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (c₀ : κ → ℂ)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  int : (∀ ζ, all_entries_in_trivial_subring ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ preserves_trivial_subring A
  witt_trunc_lift : ∀ ζ, (Λ ζ).IsSymm
  inj : Set.InjOn Λ {ζ | A ζ = c₀}
  box : ∀ ζ ∈ 𝔉, A ζ = c₀ ∧ Box c ζ
  par : ∀ ζ, valid_params_probabilistic_independence_bounds (F (root_of_unity_map ζ)) (θ (Λ ζ))
  analytic : ∀ q ∈ closure (root_of_unity_map '' 𝔉), is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt q) F
def bounded_by_rho {G : ℕ} {α : Type} (θ : triplet_structure G → α → ℂ) (𝔊 : Set (triplet_structure G)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ Λ A c₀ 𝔉 c F,
  parametrization_structure_subalgebra_preservation_and_linear_maps (K := K) (κ := κ) θ Λ A c₀ 𝔉 c F ∧ 𝔊 ⊆ Λ '' 𝔉
structure ParametrizedDataStructure {D : data_bundle_almost_complex_lattice_automorphic} {α : Type} (θ : vec_2 D.n ℝ → α → ℂ) (x₀ : vec_2 D.n ℝ) (G : (Fin K → ℂ) → sq_matrix D.n ℂ)
    (Z : (Fin K → ℂ) →ₗ[ℂ] vec_2 D.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (𝔉 : Set (Fin K → ℂ)) (c : ℝ)
    (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : x₀ ∈ D.X
  int : preserves_trivial_subring Z ∧ preserves_trivial_subring A
  pm : ∀ (X : Type) (𝓡 : Subalgebra ℂ (X → ℂ)) ζ, is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 ζ → matrix_entrywise_polynomial_growth_bound 𝓡 fun x => G (ζ x)
  aut : ∀ ζ, is_good_transform D (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = D.e2 (Z s) * G ζ
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • unit_conjugate (scaled_y0 (G ζ) x₀)‖ ≤ c ∧ is_fixed_point_condition D (G ζ) x₀ (scaled_y0 (G ζ) x₀)
  loc : ∀ p ∈ 𝔉, ∀ᶠ ζ in 𝓝 p, (is_fixed_point_condition D (G ζ) x₀ (scaled_y0 (G p) x₀) → ζ = p) ∧ ∀ y, is_fixed_point_condition D (G ζ) x₀ y → valid_params_probabilistic_independence_bounds (F (root_of_unity_map ζ)) (θ y)
  analytic : ∀ q ∈ closure (root_of_unity_map '' 𝔉), is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt q) F
def direct_sum_decomposition {D : data_bundle_almost_complex_lattice_automorphic} {α : Type} (θ : vec_2 D.n ℝ → α → ℂ) (𝔊 : Set (vec_2 D.n ℝ)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ),
  ∃ x₀ G Z A 𝔉 c F, ParametrizedDataStructure (K := K) (κ := κ) θ x₀ G Z A 𝔉 c F ∧ 𝔊 ⊆ (fun ζ => scaled_y0 (G ζ) x₀) '' 𝔉
end automorphic_transfer_framework.N
