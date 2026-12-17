module
public import Proofs.finitely_generated_submodule
import Proofs.identity_system_basis

@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open Filter probabilistic_independence_bounds probabilistic_independence_bounds.conditional_lift_independence
variable {p m : ℕ}

private theorem update_preserves_bound {d : ℕ} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d) :
    ∀ l, Function.update j l₀ (j l₀ - 1) l ≤ m + 1 := fun l => by
  have := hj l; have := hj l₀; rw [Function.update_apply]; split_ifs <;> omega

private theorem low_eq_constant_vector (d : ℕ) :
    low p m d = sup_of_scaled_elements (1 : transfer_structure_congruence p m) fun _ : Fin d => m + 1 := by
  simp only [sup_of_scaled_elements, height_inv_real_le_two, tsub_self, pow_zero, one_smul, ← Submodule.span_iUnion, low,
    Finsupp.supported_eq_span_single]
  congr 1; ext; simp [apply_group_element_at_index, Fin.exists_iff, eq_comm]

variable [Fact p.Prime] {N N₀ : theta_function_properties_trace_identities_and_valuation_bounds p m}

private theorem reflexive_trans_gen_covers_fg_subgroup (hN : N.FG) (le : N₀ ≤ N) :
    Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have : Finite N := fg_iff_finite_x.1 hN
  refine covering_interval_codimension_generators.refl_trans_gen_covers_interval (Set.Finite.of_finite_image (f := fun K : theta_function_properties_trace_identities_and_valuation_bounds p m =>
    {x : N | (x : localization_at_prime_derivation_existence_localization p m) ∈ K}) (Set.toFinite _) fun K hK K' hK' e => SetLike.ext fun x =>
      ⟨fun hx => (Set.ext_iff.1 e ⟨x, hK.2 hx⟩).1 hx,
        fun hx => (Set.ext_iff.1 e ⟨x, hK'.2 hx⟩).2 hx⟩) le

theorem decomposition_below_low {d : ℕ} (h : N ≤ low p m d) : ∃ (g : transfer_structure_congruence p m) (j : Fin d → ℕ),
    eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d ∧ eventually_identity_linear_equiv_subgroup.monotone_predicate_le g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = sup_of_scaled_elements g j := by
  refine (reflexive_trans_gen_covers_fg_subgroup (low_is_finitely_generated d) h).head_induction_on ⟨1, fun _ => m + 1, is_rational_identity d,
    degree_preservation_inv (is_rational_identity d), fun _ => le_rfl, low_eq_constant_vector d⟩ ?_
  rintro K _ block_to_move_alt - ⟨g, j, hg, -, hj, rfl⟩
  obtain ⟨k, l₀, hk, -, -, rfl⟩ := covering_interval_codimension_generators.codim_one_factorization hj block_to_move_alt
  exact ⟨g * k, _, degree_preservation_mul hg hk, degree_preservation_inv (degree_preservation_mul hg hk), update_preserves_bound hj l₀, rfl⟩

theorem fg_or_eventually.splitting_lemma_surjective_hom (h : fg_or_eventually N) : ∃ g, matrix_split_data g N := by
  rcases h with fg | cof
  · obtain ⟨d, le⟩ := fg_iff_exists_le_low.1 fg
    obtain ⟨g, j, -, -, hj, rfl⟩ := decomposition_below_low le
    exact ⟨g, d, j, hj, .inl rfl⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, e⟩ := decomposition_below_low (inf_le_right : N ⊓ low p m d ≤ _)
    refine ⟨g, d, j, hj, .inr ?_⟩
    rw [← e, show tail_span g d = tail_span 1 d by
      simp only [tail_span]; congr 1; exact Set.image_congr fun l (hl : d ≤ l) => hg.1 l hl]
    exact eq_compl_low_join_of_forall_mem hd

theorem induction_on_increasing_steps (hN : N.FG) (le : N₀ ≤ N) {P : theta_function_properties_trace_identities_and_valuation_bounds p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : transfer_structure_congruence p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) →
      j l ≤ m → N₀ ≤ sup_of_scaled_elements g j → P (sup_of_scaled_elements g j) →
      P (sup_of_scaled_elements g (Function.update j l (j l + 1)))) : P N := by
  obtain ⟨d, hd⟩ := fg_iff_exists_le_low.1 hN
  refine ((reflexive_trans_gen_covers_fg_subgroup hN le).rec (motive := fun K _ => K ≤ N → N₀ ≤ K ∧ P K)
    (fun _ => ⟨le_rfl, h₀⟩) (fun _ block_to_move_alt ih hK' => ?_) le_rfl).2
  obtain ⟨h_subfield_le, hP⟩ := ih (block_to_move_alt.le.trans hK')
  obtain ⟨g, j, -, -, hj, rfl⟩ := decomposition_below_low (hK'.trans hd)
  obtain ⟨k, l₀, -, pos, e, rfl⟩ := covering_interval_codimension_generators.codim_one_factorization hj block_to_move_alt
  have := step (g * k) d _ l₀ (update_preserves_bound hj l₀) (by have := hj l₀; simp; omega) h_subfield_le hP
  exact ⟨h_subfield_le.trans block_to_move_alt.le, e ▸ by simpa [Nat.sub_add_cancel pos] using this⟩

end entropy_decomposition_determinant.module_map_teichmuller
