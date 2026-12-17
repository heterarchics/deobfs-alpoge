module
public import Proofs.tensor_decomposition

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G closed_ball_in_X is_norm_on_R2 L Y X : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype is_norm_on_R2] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def factorizable_with_finite_types (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (core_morphism_map fl v p.1, p.2)) : ℤ)

lemma transfer_counting_function {Λ : Type} {M : ℕ} {alpha_plus_three_le_two_pow_i_two : DecidableEq H} {index_type_d_lower_bound_one : Fintype (H × G)}
    {k_times_index_type_d_bounded_by : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @tensor_sign_decomposition_2 H (H × G) _ alpha_plus_three_le_two_pow_i_two index_type_d_lower_bound_one k_times_index_type_d_bounded_by (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (scalar_smooth_implies_vector_smooth : (L → F) → Λ) : factorizable_with_finite_types Y fl (fun y v => scalar_smooth_implies_vector_smooth fun l => y (v, l)) t := by
  obtain rfl : index_type_d_lower_bound_one = instFintypeProd H G := Subsingleton.elim _ _
  obtain ⟨A, h1, h2⟩ := h
  have teichmuller_lift_one_teichmuller_lift_aggregation : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v l w => A v (scalar_smooth_implies_vector_smooth l) fun p => teichmuller_lift_one_teichmuller_lift_aggregation fun q => w ((decide (p.1 ≠ v), p.2), q), fun y => ?_⟩
  rw [h2]
  symm
  convert Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => teichmuller_lift_one_teichmuller_lift_aggregation)) _ _ fun u => ?_
  refine Finset.prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ fun ⟨a, g⟩ ⟨b, hb⟩ => ?_)
  show teichmuller_lift_one_teichmuller_lift_aggregation _ = teichmuller_lift_one_teichmuller_lift_aggregation _
  congr 2; funext q
  by_cases ha : a = v
  · simp [core_morphism_map, ha]
  · cases b
    · exact absurd hb ha
    · simp only [Bool.cond_true] at hb
      subst hb
      simp [core_morphism_map, ha]

lemma mono_sign_decomposition_complexity_degree_bounds (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : valuation_and_derivative_properties) * mono j (1, a) := by
  rw [mono, mono, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]; simp
lemma mono_zero_argument (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : valuation_and_derivative_properties) := by
  rw [mono, AddMonoidAlgebra.intCast_def, Finsupp.single_zero]; rfl
def prop_to_sign (p : Prop) : SignType := if p then 1 else 0
lemma mono_prop_zero_argument (j : ℕ) (p : Prop) : mono j (prop_to_sign p, 0) = of_submodule p := by
  rw [mono_zero_argument, prop_to_sign, of_submodule]; split_ifs <;> simp
lemma extend_preserves_predicate_complexity_degree_bounds_3 {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]; split_ifs; exacts [hg _, he _]

variable (B : partition_block X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : term_index_type J z ↪ (is_norm_on_R2 → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def compute_first_component (u : (weight_support_and_adic_conditions ⊕ is_norm_on_R2) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (field_element_from_index nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (prop_to_sign (I (toX fun p => u (.inr p))), 0) fun d => B.slice_function lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def compute_second_component (v : H) (u : (weight_support_and_adic_conditions ⊕ is_norm_on_R2) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (field_element_from_index nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (prop_to_sign (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma bounded_component_complexity_degree_bounds_2 {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(compute_first_component lo hi B I toX nm u).2| ≤ D := by
  unfold compute_first_component; split_ifs
  · refine extend_preserves_predicate_complexity_degree_bounds_3 (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2; fin_cases c <;> simp [partition_block.slice_function] <;> rw [abs_le] <;> constructor <;> omega
  · simp
lemma bounded_component_complexity_degree_bounds_3 {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(compute_second_component B nm v₀ A v u).2| ≤ D := by
  refine extend_preserves_predicate_complexity_degree_bounds_3 (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
  rintro (j | _)
  · dsimp only [Sum.elim_inl]; split_ifs
    · simpa using h j
    · simp
  · simp

def mk_interval (j : ℕ) : tensor_decomposition_data H G is_norm_on_R2 L Y where
  subsequence_convergence u := mono j (compute_first_component lo hi B I toX nm u)
  lift_modular v u := mono j (compute_second_component B nm v₀ A v u)
  good c y h := by simp [compute_first_component, h, mono_zero_argument]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (core_morphism_map fl v p.1, p.2)) : ℤ))

include hA in
lemma sum_equals_term (j : ℕ) (st : term_index_type J z) (y : H × L → F) :
    ∑ u, (mk_interval lo hi B I toX nm v₀ A j).block_diagonal_matrix_house_bound_infrastructure fl (field_element_from_index nm st) y u = B.term lo hi j I (toX y) st := by
  have hinj := injective_sign_type_construction_3 nm
  rcases st with i | o
  · have hf : ¬ field_element_from_index nm (.inl i) fail = 1 := by rw [embedding_map_inl_characterization]; simp [bool_injection]
    simp only [tensor_decomposition_data.block_diagonal_matrix_house_bound_infrastructure, mk_interval, compute_first_component, compute_second_component, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply]
    rw [mono_zero_argument]
    simp_rw [mono_sign_decomposition_complexity_degree_bounds _ (A i _ _ _)]
    simp_rw [Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single v₀ (fun v _ boolean_component_weight => by simp [boolean_component_weight, mono_zero_argument]) (by simp)]
    simp [partition_block.term, ← Finset.sum_mul, hA]
  · have hf : field_element_from_index nm (.inr o) fail = 1 := by rw [embedding_map_inl_characterization]; simp [bool_injection]
    simp only [tensor_decomposition_data.block_diagonal_matrix_house_bound_infrastructure, mk_interval, compute_first_component, compute_second_component, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply, mono_prop_zero_argument]
    rw [← Finset.mul_sum]
    have h1 : ∑ u : (H × G) × Y → F, ∏ v, (of_submodule (∀ p : (Bool × G) × Y, u (core_morphism_map fl v p.1, p.2) = 0) : valuation_and_derivative_properties) = 1 := by
      simp_rw [indicator_prod_eq_forall]
      rw [sum_indicator_unique_exists (p := True) (fun _ _ => trivial) fun _ => ⟨0, fun _ _ => rfl, fun u hu => ?_⟩, prop_to_field_indicator_true]
      funext ⟨⟨a, g⟩, w⟩
      exact hu a ((false, g), w)
    rw [h1, mul_one]
    rcases o with _ | d
    · exact mono_prop_zero_argument _ _
    · rfl

lemma sum_vanishes_when_c_not_in_range (j : ℕ) {c : weight_support_and_adic_conditions ⊕ is_norm_on_R2 → F} (hc : ¬ ∃ st, field_element_from_index nm st = c) (y : H × L → F) :
    ∑ u, (mk_interval lo hi B I toX nm v₀ A j).block_diagonal_matrix_house_bound_infrastructure fl c y u = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [tensor_decomposition_data.block_diagonal_matrix_house_bound_infrastructure, Finset.prod_eq_zero (Finset.mem_univ v₀), mul_zero]
  simp only [mk_interval, compute_second_component, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc, mono_zero_argument]; simp

include hA in
lemma equals_B (j : ℕ) (s : optional_bool) (x : closed_ball_in_X → H × L → F) :
    (mk_interval lo hi B I toX nm v₀ A j).multivariate_eval fl κ s x = B.product_eval lo hi j κ I (fun b => toX (x b)) s := by
  rw [tensor_decomposition_data.multivariate_eval, sum_reindexing_via_embedding_complexity_degree_bounds nm s _ fun b c hc => sum_vanishes_when_c_not_in_range (hc := hc) ..]
  exact Finset.sum_congr rfl fun st _ => congrArg _ (Finset.prod_congr rfl fun b _ => sum_equals_term (hA := hA) ..)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
