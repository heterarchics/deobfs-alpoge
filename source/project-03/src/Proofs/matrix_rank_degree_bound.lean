module
public import Proofs.bounded_kernel_lift_degree

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial Matrix

section ramification_height

variable {k K σ τ μ ι : Type} [Field k] [Field K] [Fintype ι]

theorem bounded_kernel_lift_property.map_of_injective_2 (A : Matrix μ ι (MvPolynomial σ k)) {β : ℕ}
    (φ : MvPolynomial σ k →+* MvPolynomial τ K) (Λ : MvPolynomial τ K →+ MvPolynomial σ k)
    (hΛ : ∀ a p, Λ (φ a * p) = a * Λ p) (lambda_phi : ∀ a, Λ (φ a) = a)
    (hφ : ∀ a, (φ a).totalDegree ≤ a.totalDegree) (h_lambda_deg : ∀ p, (Λ p).totalDegree ≤ p.totalDegree)
    (D : Set (MvPolynomial τ K)) (hD : ∀ d ∈ D, ∀ p, (d * p).totalDegree ≤ p.totalDegree)
    (hgen : ∀ c, c ∈ AddSubmonoid.closure {x | ∃ a, ∃ d ∈ D, x = φ a * d})
    (h : bounded_kernel_lift_property (A.map φ) β) : bounded_kernel_lift_property A β := by
  have key : ∀ w : ι → MvPolynomial τ K,
      (A *ᵥ fun i => Λ (w i)) = fun m => Λ ((A.map φ *ᵥ w) m) := by
    intro w; funext m
    simp only [mulVec, dotProduct, map_apply, map_sum, hΛ]
  have back : ∀ x : ι → MvPolynomial σ k,
      (A.map φ *ᵥ fun i => φ (x i)) = fun m => φ ((A *ᵥ x) m) := by
    intro x; funext m; exact (RingHom.map_mulVec φ A x m).symm
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have h0 : (A.map φ *ᵥ fun i => φ (x i)) = 0 := by
      rw [back, hx]; funext m; simp
    have gen : ∀ v : ι → MvPolynomial τ K, A.map φ *ᵥ v = 0 → (∀ i, (v i).totalDegree ≤ β) → ∀ c,
        (fun i => Λ (c * v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v boolean_component_weight h_val_lt_one_10 c
      refine AddSubmonoid.closure_induction
        (motive := fun c _ => (fun i => Λ (c * v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ?_ ?_ ?_ (hgen c)
      · rintro z ⟨a, d, hd, rfl⟩
        have hz : (fun i => Λ (φ a * d * v i)) = a • fun i => Λ (d * v i) := by
          funext i; simp [mul_assoc, hΛ]
        rw [hz]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, fun i => ?_⟩)
        · have h_forall_k_j : (A.map φ *ᵥ fun i => d * v i) = d • (A.map φ *ᵥ v) := by
            rw [← mulVec_smul]; rfl
          rw [key, h_forall_k_j, boolean_component_weight]; funext m; simp
        · exact (h_lambda_deg _).trans ((hD d hd _).trans (h_val_lt_one_10 i))
      · convert Submodule.zero_mem _ using 1; funext i; simp
      · intro z z' _ _ hz hz'
        convert Submodule.add_mem _ hz hz' using 1; funext i; simp [add_mul]
    have derivation_coefficient_uniqueness : ∀ y ∈ Submodule.span (MvPolynomial τ K)
        {v | A.map φ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}, ∀ c,
        (fun i => Λ (c * y i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v boolean_component_weight => exact gen v boolean_component_weight.1 boolean_component_weight.2
      | zero => intro c; convert Submodule.zero_mem _ using 1; funext i; simp
      | add y y' _ _ hy hy' =>
        intro c; convert Submodule.add_mem _ (hy c) (hy' c) using 1; funext i; simp [mul_add]
      | smul a y _ hy =>
        intro c; convert hy (c * a) using 1; funext i; simp [mul_assoc]
    simpa [lambda_phi] using derivation_coefficient_uniqueness _ (h.1 _ h0) 1
  · obtain ⟨x', hx', total_coeff_degree⟩ := h.2 (fun i => φ (x i)) e (by
      intro m; rw [back]; exact (hφ _).trans (he m))
    refine ⟨fun i => Λ (x' i), ?_, fun i => (h_lambda_deg _).trans (total_coeff_degree i)⟩
    rw [key, hx', back]; funext m; simp [lambda_phi]

theorem bounded_kernel_lift_property.matrix_rank_bound_rename (e : σ ≃ τ) (A : Matrix μ ι (MvPolynomial σ k)) {β : ℕ}
    (h : bounded_kernel_lift_property (A.map (rename e)) β) : bounded_kernel_lift_property A β := by
  refine bounded_kernel_lift_property.map_of_injective_2 A (rename e).toRingHom (rename e.symm).toRingHom.toAddMonoidHom ?_ ?_ ?_ ?_ {1} ?_ ?_ h
  · intro a p; simp [rename_rename]
  · intro a; simp [rename_rename]
  · intro a; exact totalDegree_rename_le _ _
  · intro p; exact totalDegree_rename_le _ _
  · rintro d rfl p; simp
  · intro c
    exact AddSubmonoid.subset_closure ⟨rename e.symm c, 1, rfl, by simp [rename_rename]⟩

theorem support_subset_implies_total_degree_le {p : MvPolynomial τ K} {q : MvPolynomial τ k}
    (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree :=
  Finset.sup_mono h

def apply_add_hom_to_coeffs [Algebra k K] (l : K →ₗ[k] k) : MvPolynomial τ K →+ MvPolynomial τ k where
  toFun p := AddMonoidAlgebra.map l.toAddMonoidHom p
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

theorem map_coeff_apply [Algebra k K] (l : K →ₗ[k] k) (p : MvPolynomial τ K) (m : τ →₀ ℕ) :
    (apply_add_hom_to_coeffs l p).coeff m = l (p.coeff m) :=
  coeff_addMonoidAlgebraMap _ _ _

theorem bounded_kernel_lift_property.bounded_kernel_lift_property_downstream [Algebra k K] (l : K →ₗ[k] k) (hl : ∀ r, l (algebraMap k K r) = r)
    (A : Matrix μ ι (MvPolynomial τ k)) {β : ℕ} (h : bounded_kernel_lift_property (A.map (map (algebraMap k K))) β) :
    bounded_kernel_lift_property A β := by
  classical
  refine bounded_kernel_lift_property.map_of_injective_2 A (map (algebraMap k K)) (apply_add_hom_to_coeffs l) ?_ ?_ ?_ ?_ (Set.range C) ?_ ?_ h
  · intro a p; ext m
    simp only [map_coeff_apply, coeff_mul, map_sum, coeff_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  · intro a; ext m; simp [map_coeff_apply, coeff_map, hl]
  · intro a; exact support_subset_implies_total_degree_le (support_map_subset _ _)
  · intro p
    refine support_subset_implies_total_degree_le fun m hm => ?_
    rw [mem_support_iff, map_coeff_apply] at hm
    rw [mem_support_iff]
    intro h0; exact hm (by rw [h0, map_zero])
  · rintro _ ⟨b, rfl⟩ p
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C])
  · intro c
    induction c using MvPolynomial.induction_on' with
    | monomial u b =>
      exact AddSubmonoid.subset_closure ⟨monomial u 1, C b, ⟨b, rfl⟩, by
        rw [map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]⟩
    | add p q hp hq => exact AddSubmonoid.add_mem _ hp hq

end ramification_height

theorem uniform_degree_bound_base_case : uniform_degree_bound_bounded_integral_presentation 0 fun _ => 0 := by
  intro g k μ ι _ _ _ _ A _ _
  have total_coeff_degree : ∀ p : MvPolynomial (Fin 0) k, p.totalDegree = 0 := fun p => by
    rw [p.eq_C_of_isEmpty]; exact totalDegree_C _
  exact ⟨fun x hx => Submodule.subset_span ⟨hx, fun i => by simp [total_coeff_degree]⟩,
    fun x e _ => ⟨x, rfl, fun i => by simp [total_coeff_degree]⟩⟩

theorem uniform_degree_bound_inductive_step (h : degree_bound_inductive_step) (n : ℕ) : uniform_degree_bound_bounded_integral_presentation n (total_degree_bound_gaussian_theta_transformations_2 n) := by
  induction n with
  | zero => exact uniform_degree_bound_base_case
  | succ n ih => exact h n _ ih

theorem exists_infinite_extension_with_retraction (k : Type) [Field k] : ∃ (K : Type) (_ : Field K) (_ : Infinite K)
    (_ : Algebra k K) (l : K →ₗ[k] k), ∀ r, l (algebraMap k K r) = r := by
  have : Infinite (FractionRing (Polynomial k)) :=
    Infinite.of_injective (algebraMap (Polynomial k) (FractionRing (Polynomial k)))
      (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap k (FractionRing (Polynomial k)))
    (LinearMap.ker_eq_bot.mpr (algebraMap k (FractionRing (Polynomial k))).injective)
  exact ⟨_, inferInstance, this, inferInstance, l, fun r => by simpa using LinearMap.congr_fun hl r⟩

theorem single_implication_prop : degree_step_implies_field_nullstellensatz := by
  intro reduce_polynomial_identity_to_S g k σ μ ι _ _ _ _ A hcard total_coeff_degree
  obtain ⟨K, _, _, _, l, hl⟩ := exists_infinite_extension_with_retraction k
  have hB := uniform_degree_bound_inductive_step reduce_polynomial_identity_to_S (Fintype.card σ) g K μ ι
    ((A.map (rename (Fintype.equivFin σ))).map (map (algebraMap k K))) hcard fun m i =>
      (support_subset_implies_total_degree_le (support_map_subset _ _)).trans
        ((totalDegree_rename_le _ _).trans (total_coeff_degree m i))
  exact bounded_kernel_lift_property.matrix_rank_bound_rename (Fintype.equivFin σ) A (bounded_kernel_lift_property.bounded_kernel_lift_property_downstream l hl _ hB)

end bounded_height_framework.bounded_integral_presentation
