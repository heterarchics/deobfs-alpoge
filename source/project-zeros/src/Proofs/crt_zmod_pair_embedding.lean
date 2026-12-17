module
public import Proofs.crt_character_approx
import Proofs.equidistribution_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' ceiling_of_N : σ → ℕ)

def combined_modulus (k : σ × Fin N) : ℕ := if k.1 ∈ ch then q' k.1 else q k.1

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

instance combined_modulus_ne_zero (k : σ × Fin N) : NeZero (combined_modulus N ch q q' k) :=
  ⟨by unfold combined_modulus; split_ifs <;> exact NeZero.ne _⟩

def zmod_pair_embedding (b : ∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) : complement_crt_type N ch q q' :=
  (fun k => ((b k.1).val : ZMod (q' k.1.1)), fun k => ((b k.1).val : ZMod (q k.1.1)))

omit [∀ α, NeZero (ceiling_of_N α)] in
theorem zmod_pair_embedding_injective : Function.Injective (zmod_pair_embedding N ch q q') := by
  intro b b' h_place_height
  funext k
  apply ZMod.val_injective
  by_cases h : k.1 ∈ ch
  · have h1 := congrArg (fun x : complement_crt_type N ch q q' => (x.1 ⟨k, h⟩).val) h_place_height
    simp only [zmod_pair_embedding, ZMod.val_natCast] at h1
    have hq : combined_modulus N ch q q' k = q' k.1 := by simp [combined_modulus, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1
  · have h1 := congrArg (fun x : complement_crt_type N ch q q' => (x.2 ⟨k, h⟩).val) h_place_height
    simp only [zmod_pair_embedding, ZMod.val_natCast] at h1
    have hq : combined_modulus N ch q q' k = q k.1 := by simp [combined_modulus, h]
    rwa [Nat.mod_eq_of_lt ((ZMod.val_lt (b k)).trans_eq hq),
      Nat.mod_eq_of_lt ((ZMod.val_lt (b' k)).trans_eq hq)] at h1

theorem zmod_pair_card_equality :
    Fintype.card (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) = Fintype.card (complement_crt_type N ch q q') := by
  simp only [Fintype.card_pi, Fintype.card_prod, ZMod.card]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k : σ × Fin N => k.1 ∈ ch)]
  congr 1
  · exact Finset.prod_congr rfl fun k _ => by simp [combined_modulus, k.2]
  · exact Finset.prod_congr rfl fun k _ => by simp [combined_modulus, k.2]

theorem zmod_pair_embedding_bijective : Function.Bijective (zmod_pair_embedding N ch q q') :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨zmod_pair_embedding_injective N ch q q', zmod_pair_card_equality N ch q q'⟩

theorem preserves_coprime_condition (Z : product_finite_type → ∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    uniform_random_variable fun o => zmod_pair_embedding N ch q q' (Z o) :=
  modular_pair_constructions.bijective_map_preserves_independent one_point_weighted_sum_probabilistic_independence_bounds (zmod_pair_embedding_bijective N ch q q')

def lifted_approximation_map {w : main_construction_data_additive_combinatorics_sieve} (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) :=
  (crt_truncation_map N ch q q' ceiling_of_N y ρ).preimage_2 (zmod_pair_embedding N ch q q') (preserves_coprime_condition N ch q q')

theorem lifted_map_evaluation_formula {w : main_construction_data_additive_combinatorics_sieve} (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (C : product_finite_type → chinese_remainder_ch_type N ch q ceiling_of_N) (Z : product_finite_type → ∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)) (h : uniform_random_variable (shifted_pair C Z)) :
    (lifted_approximation_map N ch q q' ceiling_of_N y ρ).Y Z =
      preserves_truncation Z (y.Y (fun o => crt_combine_spectral_character_approximation N ch q q' ceiling_of_N (C o, zmod_pair_embedding N ch q q' (Z o))) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) := by
  have hK : uniform_random_variable (shifted_pair C fun o => zmod_pair_embedding N ch q q' (Z o)) :=
    modular_pair_constructions.bijective_map_preserves_independent h (Function.bijective_id.prodMap (zmod_pair_embedding_bijective N ch q q'))
  show (crt_truncation_map N ch q q' ceiling_of_N y ρ).Y (fun o => zmod_pair_embedding N ch q q' (Z o)) = _
  rw [crt_truncation_map, approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ C _ hK,
    barycenter_eq_of_equivalent (Z := fun o => zmod_pair_embedding N ch q q' (Z o)) (Z' := Z) (fun ω ω' e => by simp only [e])
      (fun ω ω' e => zmod_pair_embedding_injective N ch q q' e)]
  rfl

end Box

theorem main_transference_theorem_spectral_character_approximation (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.field_sieve_data sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → structure_with_cell_distance_bound w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : product_finite_type → ZMod (q' α)), uniform_random_variable X →
        |norm_from_origin ((ζ' α h).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : product_finite_type → ∀ k : σ × Fin N, ZMod (q k.1), uniform_random_variable X → w.approximation_sequence (y.Y X) R D o ∧
        dist (y.Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∃ (ceiling_of_N : σ → ℕ) (_ : ∀ α, NeZero (ceiling_of_N α)),
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (ceiling_of_N α) P) ∧
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) ∧
      (∀ α ∈ ch, Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T) ≤ Real.log (ceiling_of_N α)) ∧
      ∀ Z : product_finite_type → (∀ k : σ × Fin N, ZMod (combined_modulus N ch q q' k)), uniform_random_variable Z →
        dist ((lifted_approximation_map N ch q q' ceiling_of_N y (S ^ 10).toNNReal).Y Z)
            (((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
              (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction)).preimage_2
              (zmod_pair_embedding N ch q q') (preserves_coprime_condition N ch q q')).Y Z) ≤
          (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) ∧
        w.approximation_sequence ((lifted_approximation_map N ch q q' ceiling_of_N y (S ^ 10).toNNReal).Y Z)
          (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
          (D - N * ∑ α ∈ ch, sum_of_integrals sc.n (a α) *
              (Real.log (q α) - Real.log (q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) +
            ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
          (o + 2 / sc.T) := by
  obtain ⟨c, hc⟩ := main_crt_approximation hH
  refine ⟨c, fun w hw sc g S z hM σ _ _ N a q Ω _ hF J M hM₁ hM₂ h_m3_exists ch q' _ hq₁ hq₂ ζ' hζ y R D o ε hy
    hR₁ hR₂ obtain_extra_2 d_bound ho₁ ho₂ hε₁ hε₂ => ?_⟩
  obtain ⟨ceiling_of_N, h_n_inl, h₁, h₂, h₃, h₄⟩ := hc w hw sc g S z hM σ N a q Ω hF J M hM₁ hM₂ h_m3_exists ch q' hq₁ hq₂ ζ' hζ y R D
    o ε hy hR₁ hR₂ obtain_extra_2 d_bound ho₁ ho₂ hε₁ hε₂
  exact ⟨ceiling_of_N, h_n_inl, h₁, h₂, h₃, fun Z one_point_weighted_sum_probabilistic_independence_bounds => h₄ _ (preserves_coprime_condition N ch q q' Z one_point_weighted_sum_probabilistic_independence_bounds)⟩

end spectral_character_approximation
