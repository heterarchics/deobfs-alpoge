import Proofs.witt_vector_filtration_6
import Proofs.witt_vector_ghost_component
import Proofs.witt_reindex_weight

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.height_bound_implications.ratio_in_submodule
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize cone_lift_structure independent_pair_structure coordinate_dependence)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)
open Fintype (card)
open bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.number_field_p_adic_transfer.reduction_step_mod_p (witt_vector_coefficient_power ev_ghost_component ghost_component_in_weighted_ball ghost_component_in_unit_ball filtered_module_monotone_in_threshold
  ball_weight_bound)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def witt_vector_coeff_power (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S := w.coeff 0 ^ p ^ (n - 1)

private def encode_pair_option (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem encode_pair_injective (j : μ) (f : φ) (b : Bool) :
    Function.Injective (encode_pair_option (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [encode_pair_option]

private def matrix_step_sub (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → local_chart_data_theta_series_lie_algebra (alg_closure p) n (Option ζ)) :
    local_chart_data_theta_series_lie_algebra (alg_closure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ) :=
  ∑ f, witt_vector_coefficient_power p (alg_closure p) n (.inl (.inr (j, .inl (f, c)))) * pull p (alg_closure p) n (encode_pair_option j f b) (R' f)

theorem evaluation_decomposition_with_witt_vectors (option_ext_witt_vector : graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → local_chart_data_theta_series_lie_algebra (alg_closure p) n ζ) (hR : ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : local_chart_data_theta_series_lie_algebra (alg_closure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ),
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (alg_closure p) S] [CharP S p] (x : valuation_ring_structure p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (alg_closure p) _ x P = witt_vector_coeff_power p n (x (.inl (.inr (j, .inr 1)))) * ∑ f, witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, 2))))) *
            witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (alg_closure p) _ (Z f) (R f) ∧
        ev (alg_closure p) _ x Q = ∑ f, witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, 3))))) *
            witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (alg_closure p) _ (Z f) (R f) +
          witt_vector_coeff_power p n (x (.inr (j, none))) * ∑ f, witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, 2))))) *
            witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (alg_closure p) _ (Z f) (R f) := by
  have hpf : pullback_properties p (alg_closure p) n := bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.main_existence_result p (alg_closure p) n
  choose R' hR' using fun f => option_ext_witt_vector p (alg_closure p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_weight_bound_11 : ∀ f b, pull p (alg_closure p) n (encode_pair_option (ι := ι) j f b) (R' f) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (encode_pair_injective j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (hR' f).1)
  have h_sum_bound_23 : ∀ c b, matrix_step_sub (ι := ι) p n j c b R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) := fun c b =>
    Submodule.sum_mem _ fun f _ => norm_set_mul (ghost_component_in_unit_ball hn _) (h_weight_bound_11 f b)
  have h_pull : ∀ f, pull p (alg_closure p) n (encode_pair_option (ι := ι) j f true) (R' f) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (encode_pair_injective j f true)).1 τ _ _ (ball_weight_bound (fun o => by
      cases o with
      | none => simpa [encode_pair_option] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have complex_sign_to_zmod2 : ∀ (S : Type) [CommRing S] [Algebra (alg_closure p) S] [CharP S p]
      (x : valuation_ring_structure p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (alg_closure p) _ x (pull p (alg_closure p) n (encode_pair_option j f b) (R' f)) =
        witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (alg_closure p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (encode_pair_injective j f b)).2.2.1 S x]
    have he : x ∘ encode_pair_option j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [encode_pair_option]
      | some i => simp only [Function.comp_apply, encode_pair_option, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have h_forall_alg : ∀ (S : Type) [CommRing S] [Algebra (alg_closure p) S] [CharP S p]
      (x : valuation_ring_structure p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × coordinate_dependence ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (alg_closure p) _ x (matrix_step_sub p n j c b R') = ∑ f, witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, c))))) *
        witt_vector_coeff_power p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (alg_closure p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [matrix_step_sub, map_sum, map_mul, ev_ghost_component hn, complex_sign_to_zmod2 S x Z hx, mul_assoc]
    rfl
  refine ⟨witt_vector_coefficient_power p (alg_closure p) n (.inl (.inr (j, .inr 1))) * matrix_step_sub p n j 2 true R',
    matrix_step_sub p n j 3 false R' + witt_vector_coefficient_power p (alg_closure p) n (.inr (j, none)) * matrix_step_sub p n j 2 true R', ?_, ?_, ?_, ?_⟩
  · refine filtered_module_monotone_in_threshold (norm_set_mul (ghost_component_in_weighted_ball hn τ _) (Submodule.sum_mem _ fun f _ =>
      norm_set_mul (filtered_module_monotone_in_threshold (ghost_component_in_weighted_ball hn τ _) (hτ.2 f).2.1) (h_pull f))) (le_of_eq ?_)
    ring
  · exact filtered_module_monotone_in_threshold (norm_set_mul (ghost_component_in_unit_ball hn _) (h_sum_bound_23 2 true)) (by push_cast; linarith)
  · exact add_mem (filtered_module_monotone_in_threshold (h_sum_bound_23 3 false) (by push_cast; linarith))
      (filtered_module_monotone_in_threshold (norm_set_mul (ghost_component_in_unit_ball hn _) (h_sum_bound_23 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := h_forall_alg S x Z hx 2 true
    have h0 := h_forall_alg S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, ev_ghost_component hn, h1]
      rfl
    · rw [map_add, map_mul, ev_ghost_component hn, h1, h0]
      rfl

end bounded_height_framework_2.witt_vector_valuation_filtration
