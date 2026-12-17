import Proofs.root_system_eigenspace

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure triangular_group_structure {Φ : Type} (ρ : Φ → G →+ G) (φ₁ : Φ) : Prop where
  r1 : ∀ (S : Submodule ℝ G) x, (∀ φ, ρ φ x ∈ S) → x ∈ S
  r2 : ∀ φ ψ u x, ρ φ ⁅ρ ψ u, x⁆ = ⁅ρ ψ u, ρ φ x⁆
  minimum_exponential_sum_implies_zero_derivative : ∀ ψ u, ρ φ₁ (ρ ψ u) = ρ ψ u
def auxiliary_structure_analytic_functions_and_graded_rings {Φ : Type} (ρ : Φ → G →+ G) (S : Submodule ℝ G) : Prop := ∀ φ, ∀ x ∈ S, ρ φ x ∈ S

theorem map_preserves_sup_of_submodules {κ : Sort _} {S : κ → Submodule ℝ G} {P : Submodule ℝ G} (f : G →+ G) (h : ∀ i, ∀ x ∈ S i, f x ∈ P) :
    ∀ x ∈ ⨆ i, S i, f x ∈ P := fun _ hx =>
  iSup_induction S (motive := fun x => f x ∈ P) hx h (by simp) fun x y a b => by simpa using add_mem a b

namespace triangular_group_structure
variable {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : triangular_group_structure ρ φ₁) {W : ℤ → Submodule ℝ G} {H : G}
include R
theorem zmod_char_group_homomorphism : local_data_structure_local_embedding_approximation_2 (auxiliary_structure_analytic_functions_and_graded_rings ρ) := by
  refine ⟨fun S a φ x h => (mem_iInf _).2 fun i => a i φ x ((mem_iInf _).1 h i),
    fun S a φ => map_preserves_sup_of_submodules _ fun i x h => mem_iSup_of_mem i (a i φ x h), fun S a φ x h => mem_iff_ad_zero.2 fun s m => ?_,
    fun S a φ => map_preserves_sup_of_submodules _ fun s => map_preserves_sup_of_submodules _ fun m => ?_⟩
  · rw [← lie_skew, neg_eq_zero]
    refine R.r1 (LinearMap.ker (ad (ρ φ x))) s fun ψ => ?_
    show ⁅ρ φ x, ρ ψ s⁆ = 0
    rw [← lie_skew, ← R.r2, mem_iff_ad_zero.1 h _ (a ψ s m), map_zero, neg_zero]
  · rintro _ ⟨x, rfl⟩
    refine R.r1 ⟨⟨⟨{s | ∀ x : G, ρ φ ⁅s, x⁆ ∈ joint_range S}, fun a b x => by rw [add_lie, map_add]; exact add_mem (a x) (b x)⟩,
      fun x => by simp⟩, fun c s a x => by simpa using a (c • x)⟩ s (fun ψ x => ?_) x
    rw [R.r2]
    exact mem_iSup_of_mem _ (mem_iSup_of_mem (a ψ s m) ⟨_, rfl⟩)
theorem M_of (h : ∀ b, auxiliary_structure_analytic_functions_and_graded_rings ρ (W b)) (s : weight_data_structure_analytic_structural_axioms W H) : weight_data_structure_analytic_structural_axioms W (ρ φ₁ H) := fun b x m =>
  R.r1 ((W (b + 1)).comap (ad (ρ φ₁ H) - (b : ℝ) • (1 : End ℝ G) :)) x fun ψ => by
    have := h _ φ₁ _ (s b _ (h b ψ x m))
    rwa [map_sub, ← lie_skew, map_neg, R.r2, lie_skew, Int.cast_smul_eq_zsmul, map_zsmul, R.minimum_exponential_sum_implies_zero_derivative,
      ← Int.cast_smul_eq_zsmul ℝ] at this
theorem span_covers_top (F : filtration_structure_filtration_weight_decomposition W) (s : weight_data_structure_analytic_structural_axioms W (ρ φ₁ H)) (c : ℝ) : auxiliary_structure_analytic_functions_and_graded_rings ρ (ev (ρ φ₁ H) c) := fun φ x m => J_mem_ev_J.2 (by
  by_cases n : x = 0
  · simp [n]
  obtain ⟨b, rfl, -⟩ := F.degree_2 s n (J_mem_ev_J.1 m)
  rw [← R.r2, J_mem_ev_J.1 m, Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul])
theorem invariant_subspace_under_lie_action [FiniteDimensional ℝ G] (F : filtration_structure_filtration_weight_decomposition W) (h : ∀ b, auxiliary_structure_analytic_functions_and_graded_rings ρ (W b)) {r : ℕ} {e f : Fin r → G} (E : period_domain_seminorm_axiom_bundle e f) {l : Fin r → ℝ}
    (p_adic_prime_nonzero : ∀ i, 0 < l i) (analytic : StrictAnti l) (s : weight_data_structure_analytic_structural_axioms W (period_domain_seminorm_axiom_bundle.has_transition e f l)) {t : Finset (Fin r)} (up : ∀ i ∈ t, ∀ j ∉ t, i < j) :
    (∀ z ∈ W 0, ad_invariant_submodule_filtration_weight_decomposition z (ev (period_domain_seminorm_axiom_bundle.shifted_set e f t) 2)) ∧ auxiliary_structure_analytic_functions_and_graded_rings ρ (ev (period_domain_seminorm_axiom_bundle.shifted_set e f t) 2) := by
  have st : ∀ z ∈ W 0, ad_invariant_submodule_filtration_weight_decomposition z (ev (period_domain_seminorm_axiom_bundle.shifted_set e f t) 2) := fun z => E.lift_matrix_invariance p_adic_prime_nonzero (fun i a j b => analytic (up i a j b))
    (fun i => F.star_preserves_lie_bracket (F.w_is_grade_zero s (E.linear_combination_commutes_with_coroot l i)) 0) fun x m n c k => by
      obtain ⟨b, rfl, q⟩ := F.degree_2 s n k
      exact_mod_cast (q 0).1 m
  have s' := R.M_of h s
  obtain ⟨u, h1, h2, h3⟩ := F.conj s s'
  have := E.proportional_entries_from p_adic_prime_nonzero analytic (R.zmod_char_group_homomorphism.map u h1) (fun c => by
    convert R.span_covers_top F s' c using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [mem_map_equiv, u.symm_apply_apply, J_mem_ev_J, J_mem_ev_J, ← h2, ← map_smul, u.injective.eq_iff]) t
  exact ⟨st, h3 _ (st _ (F.w_is_grade_zero s (lie_self _))) (st _ (F.w_is_grade_zero s' (lie_self _))) ▸ this⟩
end triangular_group_structure

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
section
variable {θ : G →ₗ[ℝ] G} {y w N N' : G} {a b : ℝ}
variable (κ θ y) in
def equiv_data_structure_approximation_exponent_transfer (u : G) : G →ₗ[ℝ] ℝ := ⟨⟨fun N => quasi_parallelogram_law κ θ ⁅bracket_scaled y N, u⁆ u, fun a b => by
  simp only [bracket_scaled, add_lie, smul_add, map_add, LinearMap.add_apply]⟩, fun c a => by
  simp only [bracket_scaled, smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  ring⟩
theorem cone_membership_additive (h : N ∈ eigenvalue_bound_set κ θ y w a) (h' : N' ∈ eigenvalue_bound_set κ θ y w b) {s : ℝ} (s0 : 0 ≤ s) : N + s • N' ∈ eigenvalue_bound_set κ θ y w (a + s * b) :=
  ⟨add_mem h.1 (smul_mem _ _ h'.1), fun u m => by
    show _ ≤ equiv_data_structure_approximation_exponent_transfer κ θ y u _
    rw [map_add, map_smul, add_mul, mul_assoc]
    exact add_le_add (h.2 u m) (mul_le_mul_of_nonneg_left (h'.2 u m) s0)⟩
theorem cone_nonneg_combination_closed {ι : Type} [Fintype ι] {N : ι → G} {t : ι → ℝ} (h : ∀ j, N j ∈ eigenvalue_bound_set κ θ y w 0) (t0 : ∀ j, 0 ≤ t j) :
    ∑ j, t j • N j ∈ eigenvalue_bound_set κ θ y w 0 := ⟨sum_mem fun j _ => smul_mem _ _ (h j).1, fun u m => by
  show _ ≤ equiv_data_structure_approximation_exponent_transfer κ θ y u _
  rw [map_sum, zero_mul]
  exact Finset.sum_nonneg fun j _ => (mul_nonneg (t0 j) ((zero_mul _).ge.trans ((h j).2 u m))).trans_eq
    ((equiv_data_structure_approximation_exponent_transfer κ θ y u).map_smul _ _).symm⟩
theorem cone_level_zero_from_positive (C : cartan_involution_structure κ θ) (a0 : 0 ≤ a) (h : N ∈ eigenvalue_bound_set κ θ y w a) : N ∈ eigenvalue_bound_set κ θ y w 0 :=
  ⟨h.1, fun u m => (mul_le_mul_of_nonneg_right a0 (C.twisted_form_nonneg u)).trans (h.2 u m)⟩
end

variable [TopologicalSpace G]
structure structure_ambient_group_axioms (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ ex : G → G →ₗ[ℝ] G) (X : Set G) (p : G → ∀ r, (Fin r → G) → Prop)
    (T : G → G → G → Prop) : Prop where
  theorem_combining_ld_tb : ∀ y ∈ X, complex_structure_data κ (θ y) y (p y)
  coefficient_true_branch : ∀ y v, θ y v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆
  wt : ∀ y ∈ X, ∀ r e, p y r e → ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅h_lift_zmod e (θ y ∘ e) i, x⁆ = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k
  trace_divisibility_bound : ∀ y ∈ X, ∀ r e (t : Fin r → ℝ), p y r e → (∀ i, 0 < t i) →
    T (∑ i, (-2 * (t i - 1)) • e i) y (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)))
  lie : ∀ Z x y, ex Z ⁅x, y⁆ = ⁅ex Z x, ex Z y⁆
  iso : ∀ Z x y, κ (ex Z x) (ex Z y) = κ x y
  mem : ∀ Z, ∀ y ∈ X, ex Z y ∈ X
  inv : ∀ Z v, ex Z (ex (-Z) v) = v
  span_covers_top : ∀ Z (c : ℝ) v, ⁅Z, v⁆ = c • v → ex Z v = Real.exp c • v
  star_preserves_lie_bracket : ∀ Z S, ad_invariant_submodule_filtration_weight_decomposition Z S → ∀ v ∈ S, ex Z v ∈ S
  cont : ∀ v, Continuous fun Z => ex Z v
  co_exp_ad_eq_xi : ∀ Z Y x y, T Y x y → T (ex Z Y) (ex Z x) (ex Z y)
  cl : IsClosed X
  lt : ∀ S : Submodule ℝ G, (∀ y ∈ X, ∀ v, ∃ s ∈ S, ⁅y, v - s⁆ = 0) →
    (∀ y ∈ X, ∀ O ∈ 𝓝 (0 : G), ∀ᶠ x in 𝓝[X] y, ∃ Z ∈ S, Z ∈ O ∧ x = ex Z y) ∧
    ∀ q : G → Prop, (∀ x ∈ X, ∀ Z ∈ S, q x → q (ex Z x)) → ∀ x ∈ X, ∀ y ∈ X, q x → q y

variable {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y E w N Z : G}
namespace structure_ambient_group_axioms
variable (M : structure_ambient_group_axioms κ θ ex X p T)
include M
theorem theta_commutes_with_exponential (Z y v : G) : θ (ex Z y) (ex Z v) = ex Z (θ y v) := by simp only [M.coefficient_true_branch, map_add, map_smul, M.lie]
theorem invariant_under_exponential (Z y u v : G) : quasi_parallelogram_law κ (θ (ex Z y)) (ex Z u) (ex Z v) = quasi_parallelogram_law κ (θ y) u v := by
  rw [cartan_involution_structure.twisted_bilinear_form_eval, cartan_involution_structure.twisted_bilinear_form_eval, M.theta_commutes_with_exponential, M.iso]
theorem le_exp_sub_one (v : G) : ex 0 v = v := by simpa using M.span_covers_top 0 0 v (by simp)
theorem analytic_extension_composition (st : ∀ b, ad_invariant_submodule_filtration_weight_decomposition Z (W b)) {b : ℤ} {x : G} (h : x ∈ to_onnf_abbrev W (θ y) b) : ex Z x ∈ to_onnf_abbrev W (θ (ex Z y)) b :=
  ⟨M.star_preserves_lie_bracket _ _ (st _) _ h.1, mem_comap.2 (M.theta_commutes_with_exponential Z y x ▸ M.star_preserves_lie_bracket _ _ (st _) _ h.2)⟩
end structure_ambient_group_axioms

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [T2Space G] [FiniteDimensional ℝ G]
theorem bilinear_form_diagonal_continuous (B : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) : Continuous fun v => B v v := by
  have : ∀ v, B v v = ∑ i, (finBasis ℝ G).coord i v * B (finBasis ℝ G i) v := fun v => by
    nth_rw 1 [← (finBasis ℝ G).sum_repr v]
    simp [-Basis.sum_repr]
  rw [funext this]
  exact continuous_finset_sum _ fun i _ => (LinearMap.continuous_of_finiteDimensional _).mul
    (LinearMap.continuous_of_finiteDimensional _)
theorem cone_is_closed_filtration_weight_decomposition {θ : G →ₗ[ℝ] G} {c : ℝ} : IsClosed (eigenvalue_bound_set κ θ y w c) := by
  refine (ev w 2).closed_of_finiteDimensional.inter (s₂ := {N | ∀ u ∈ ev w 2, c * quasi_parallelogram_law κ θ u u ≤ equiv_data_structure_approximation_exponent_transfer κ θ y u N}) ?_
  simp only [Set.setOf_forall]
  exact isClosed_biInter fun u _ => isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)
theorem cone_zero_locally_from_positive {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} (P : complex_structure_data κ θ y p) {c : ℝ} (c0 : 0 < c)
    (h : N ∈ eigenvalue_bound_set κ θ y w c) : ∀ᶠ N' in 𝓝 N, N' ∈ ev w 2 → N' ∈ eigenvalue_bound_set κ θ y w 0 := by
  have : Continuous fun N' => 16 * (quasi_parallelogram_law κ θ (N' - N) (N' - N) * quasi_parallelogram_law κ θ y y) :=
    continuous_const.mul (((bilinear_form_diagonal_continuous _).comp (continuous_sub_right N)).mul continuous_const)
  filter_upwards [(this.tendsto' N 0 (by simp)).eventually_lt_const (pow_pos c0 2)] with N' d m
  exact cone_level_zero_from_positive P.tocartan_involution_structure (half_pos c0).le (approximate_eigenvector_membership P c0 h m d)

namespace structure_ambient_group_axioms
variable (M : structure_ambient_group_axioms κ θ ex X p T) (hy : y ∈ X) (structure_morphism_data : principal_element_conditions (θ y) y E w)
include M hy structure_morphism_data
theorem span_membership_set (st : ad_invariant_submodule_filtration_weight_decomposition Z (ev w 2)) (h : N ∈ eigenvalue_bound_set κ (θ y) y w 0) : ex Z N ∈ eigenvalue_bound_set κ (θ y) y w 0 := by
  have P := M.theorem_combining_ld_tb y hy
  have st' : ∀ t : ℝ, ∀ v ∈ ev w 2, ex (t • Z) v ∈ ev w 2 := fun t => M.star_preserves_lie_bracket _ _ fun v m => by
    rw [smul_lie]
    exact smul_mem _ _ (st v m)
  have k : ∀ N c, 0 < c → N ∈ eigenvalue_bound_set κ (θ y) y w c → ex Z N ∈ eigenvalue_bound_set κ (θ y) y w 0 := fun N c c0 h => by
    have matrix_entry_bound_conjTranspose : Continuous fun t : ℝ => ex (t • Z) N := (M.cont N).comp (continuous_id.smul continuous_const)
    have : IsClopen {t : ℝ | ex (t • Z) N ∈ eigenvalue_bound_set κ (θ y) y w 0} := ⟨cone_is_closed_filtration_weight_decomposition.preimage matrix_entry_bound_conjTranspose, isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨c', c1, k⟩ := structure_morphism_data.ad_surjective P ht fun u m => by
        obtain ⟨v, q⟩ := structure_morphism_data.pair_element P c0 h _ (st' (-t) u m)
        exact ⟨ex (t • Z) v, by rw [← M.lie, ← M.lie, ← q, neg_smul, M.inv]⟩
      exact ((matrix_entry_bound_conjTranspose.tendsto t).eventually (cone_zero_locally_from_positive P c1 k)).mono fun t' q => q (st' _ _ h.1)⟩
    simpa using (this.eq_univ ⟨0, by simpa [M.le_exp_sub_one] using cone_level_zero_from_positive P.tocartan_involution_structure c0.le h⟩).ge (Set.mem_univ 1)
  have matrix_entry_bound_conjTranspose : Continuous fun s : ℝ => ex Z (N + s • (-2 : ℝ) • E) := (LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  exact cone_is_closed_filtration_weight_decomposition.mem_of_tendsto (b := 𝓝[>] 0) ((matrix_entry_bound_conjTranspose.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun s (q : 0 < s) => k _ _ (by positivity) (cone_membership_additive h (structure_morphism_data.lift_mul_invariance P) q.le))

theorem lift_preserves_property_probabilistic_independence_bounds (F : filtration_structure_filtration_weight_decomposition W) (D : Dual κ W) (st : ∀ z ∈ W 0, ad_invariant_submodule_filtration_weight_decomposition z (ev w 2)) : ∃ B, ∀ x ∈ X, ∀ N ∈ eigenvalue_bound_set κ (θ y) y w 0,
    ∃ y', T N x y' ∧ quasi_parallelogram_law κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B := by
  have P := M.theorem_combining_ld_tb y hy
  refine ⟨2 * quasi_parallelogram_law κ (θ y) (y - θ y E) (y - θ y E) + 2 * quasi_parallelogram_law κ (θ y) E E, fun x hx =>
    (M.lt (W 0) fun y h => Iwasawa_decomposition (M.theorem_combining_ld_tb y h) F D).2 (fun x => ∀ N ∈ eigenvalue_bound_set κ (θ y) y w 0, ∃ y', T N x y' ∧
      quasi_parallelogram_law κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ _) (fun x _ Z m h N k => ?_) y hy x hx fun N k => ?_⟩
  · obtain ⟨y', a, b⟩ := h _ (M.span_membership_set hy structure_morphism_data (st _ (neg_mem m)) k)
    have := M.co_exp_ad_eq_xi Z _ _ _ a
    rw [← M.invariant_under_exponential Z, map_add (ex Z), map_smul (ex Z)] at b
    rw [M.inv] at this b
    exact ⟨_, this, b⟩
  · obtain ⟨r, e, t, perm_cond_apply, -, a1, a2, a3, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := structure_morphism_data.split P le_rfl k
    refine ⟨_, a3 ▸ M.trace_divisibility_bound y hy r e t perm_cond_apply fun i => by linarith [(a1 i).1], ?_⟩
    have : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)) + (2 : ℝ)⁻¹ • N =
        y - θ y E + θ y (∑ k, (t k)⁻¹ • e k) := by
      rw [a3, a2, map_sum, map_sum, Finset.smul_sum, add_assoc, sub_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul]; module)
    rw [this]
    rw [← P.twisted_form_theta_invariant] at a_le_t_minus_invR_times_J_with_Q
    generalize θ y (∑ k, (t k)⁻¹ • e k) = v at a_le_t_minus_invR_times_J_with_Q ⊢
    generalize y - θ y E = u
    have := P.twisted_form_nonneg (u - v)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
    linarith
end structure_ambient_group_axioms

end almost_complex_lattice_automorphic.N.A
