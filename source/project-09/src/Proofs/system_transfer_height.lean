import Proofs.height_bound_growth
import Proofs.bounded_degree_system
import Proofs.monomial_product_homogeneity
import Proofs.height_bound_frames

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
open elimination_height_bounds NumberField Height MvPolynomial Module V V.height_bound_system

def system_transfer_property : Prop :=
  ∀ (S T : System) (sign_eq_eval : S.σ ≃ T.σ) (f_def : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B),
    (∀ l, T.β (Equiv.sumCongr sign_eq_eval f_def l) = eB ⟨S.β l, Set.mem_range_self l⟩) →
    (∀ i, T.ρ (f_def i) = rename (Equiv.sumCongr sign_eq_eval f_def) (S.ρ i)) → ∀ (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ),
      0 ≤ ε → height_bound_property_height_bound_growth_functions T (Equiv.sumCongr sign_eq_eval f_def '' Λ) 𝒟 a b ε (fun _ _ _ => True) →
        height_bound_property_height_bound_growth_functions S Λ 𝒟 a b ε fun _ _ _ => True

def transfer_implies_height_bound : Prop := system_transfer_property → trivial_good_implies_height_bound

def scaling_invariance_property : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (c : S.B → F), (∀ b, c b ≠ 0) →
    log_height_of_weighted_minor S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
        log_height_of_weighted_minor S Λ x v ∧
      defect_sum_over_finite_places S.β Λ (fun l => c (S.β l) * x l) = defect_sum_over_finite_places S.β Λ x

def scaling_invariance_implies_lead_good_to_trivial : Prop := scaling_invariance_property → scaled_height_invariance

open Classical in
def action_2 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (x : S.σ ⊕ S.ν → F)
    (b : S.B → S.σ ⊕ S.ν) (l : S.σ ⊕ S.ν) : ℝ :=
  if l ∈ Λ then abv (x l) else abv (x (b (S.β l)))

def system_weighted_sum : Prop :=
  ∀ (S : System) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) →
      abv (∑ i, f i) ≤ κ * m) → ∀ (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) →
    ∀ (s : S.σ) (b : S.σ ⊕ S.ν), S.β b = S.β (.inl s) → ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (x b) * abv (determinant_evaluation_bound.reindexed_matrix_det S v I) ≤
        κ * abv (x (I t)) * abv (determinant_evaluation_bound.reindexed_matrix_det S v (Function.update I t b))

def determinant_comparison_property : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.valid_induction_hypothesis x v → (∀ l ∈ Λ, x l ≠ 0) → ∀ (lead : S.B → S.σ) (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
    ∀ b : S.B → S.σ ⊕ S.ν, (∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) →
    (∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s))))) → (∀ s, x (b (S.β (.inl s))) ≠ 0) →
      ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
        ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
          abv (determinant_evaluation_bound.reindexed_matrix_det S v J) * ∏ t, action_2 S Λ abv x b (I t) ≤
            κ ^ Fintype.card S.σ * abv (determinant_evaluation_bound.reindexed_matrix_det S v I) * ∏ t, action_2 S Λ abv x b (J t)

def triangle_bound_implies_determinant_bound_valuation_height_bounds_10_3 : Prop := system_weighted_sum → determinant_comparison_property

open Classical in
def main_nonvanishing_bound : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.lead_is_section lead → ∀ (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v → S.is_normalized_x lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ (abv : AbsoluteValue F ℝ) (κ : ℝ), 1 ≤ κ →
    (∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) →
      ∃ (interleaved_element_construction : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν), (∀ t, S.β (I t) = S.β (.inl t)) ∧
        (∀ t, S.β (interleaved_element_construction (S.β (.inl t))) = S.β (.inl t)) ∧ (∀ t, abv (x (I t)) ≤ abv (x (interleaved_element_construction (S.β (.inl t))))) ∧
        (∀ t, x (interleaved_element_construction (S.β (.inl t))) ≠ 0) ∧
        (∀ s, abv (x (interleaved_element_construction (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
        ∀ c : S.σ → Fin 3, (∀ t : S.independent_pair_structure lead, I t.1 ∈ Λ → c t.1 = 0) →
          (∀ t, S.frame_ratio lead x (interleaved_element_construction, I, c) t ≠ 0) → S.frame_determinant_system_frame lead x v (interleaved_element_construction, I, c) ≠ 0 ∧
            ∀ I' J' : S.σ → S.σ ⊕ S.ν, S.β ∘ I' = S.β ∘ Sum.inl → S.β ∘ J' = S.β ∘ Sum.inl →
              abv (weighted_minor_determinant Λ x v I' J') ≤ κ ^ Fintype.card S.σ * ((∏ s, abv (x (interleaved_element_construction (S.β (.inl s))))) *
                (∏ t : S.independent_pair_structure lead, if I t.1 ∈ Λ then 1 else abv (S.frame_ratio lead x (interleaved_element_construction, I, c) t)) *
                  abv (S.frame_determinant_system_frame lead x v (interleaved_element_construction, I, c)))

def abs_value_product_ratio : Prop := determinant_comparison_property → main_nonvanishing_bound

def infinite_place_bound_valuation_height_bounds_10 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.lead_is_section lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v → S.is_normalized_x lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : InfinitePlace F, ∃ k : S.Frame, (S.frame_determinant_system_frame lead x v k ≠ 0 ∧ ∀ t, S.frame_ratio lead x k t ≠ 0) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (weighted_minor_determinant Λ x v I J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
          ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v k))

def infinite_place_bound_conditional : Prop := main_nonvanishing_bound → infinite_place_bound_valuation_height_bounds_10

def finite_place_bound_valuation_height_bounds_10 : Prop :=
  ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.lead_is_section lead → ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v → S.is_normalized_x lead x → (∀ l ∈ Λ, x l ≠ 0) →
    ∀ w : FinitePlace F, ∃ k : S.Frame, (S.frame_determinant_system_frame lead x v k ≠ 0 ∧ ∀ t, S.frame_ratio lead x k t ≠ 0) ∧
      ((∃ t, w (S.frame_ratio lead x k t) ≠ 1) → ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l')) ∧
      ∀ I J : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → S.β ∘ J = S.β ∘ Sum.inl →
        w (weighted_minor_determinant Λ x v I J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frame_determinant_system_frame lead x v k)

def finite_place_bound_conditional : Prop := main_nonvanishing_bound → finite_place_bound_valuation_height_bounds_10

def combine_infinite_finite_bounds_valuation_height_bounds_10_3 : Prop := infinite_place_bound_valuation_height_bounds_10 → finite_place_bound_valuation_height_bounds_10 → place_decomposition_height_bound_height_bound_growth_functions_2

end bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
