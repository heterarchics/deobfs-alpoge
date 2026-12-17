module

public import Proofs.automorphism_energy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.zmod_swap_and_equiv_fun_prod
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {D : Type} [Fintype D] [DecidableEq D]

def zmod_prod_swap {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) : ZMod q₁ × ZMod q₂ ≃ ZMod q₂ × ZMod q₁ where
  toFun p := if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1)
  invFun p := if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1)
  left_inv := by
    rintro ⟨a, u⟩
    by_cases hu : u.val < q₁
    · have ha : ((a.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)]; exact a.val_lt
      simp only [hu, if_true]
      rw [if_pos ha]
      refine Prod.ext ?_ ?_
      · show (((a.val : ZMod q₂)).val : ZMod q₁) = a
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h), ZMod.natCast_zmod_val]
      · show (((u.val : ZMod q₁)).val : ZMod q₂) = u
        rw [ZMod.val_cast_of_lt hu, ZMod.natCast_zmod_val]
    · simp only [hu, if_false]
  right_inv := by
    rintro ⟨c, b⟩
    by_cases hc : c.val < q₁
    · have hb : ((b.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h)]; exact b.val_lt
      simp only [hc, if_true]
      rw [if_pos hb]
      refine Prod.ext ?_ ?_
      · show (((c.val : ZMod q₁)).val : ZMod q₂) = c
        rw [ZMod.val_cast_of_lt hc, ZMod.natCast_zmod_val]
      · show (((b.val : ZMod q₂)).val : ZMod q₁) = b
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h), ZMod.natCast_zmod_val]
    · simp only [hc, if_false]

theorem zmod_prod_swap_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₁ × ZMod q₂) :
    zmod_prod_swap h p = if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1) := rfl

theorem zmod_prod_swap_symm_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₂ × ZMod q₁) :
    (zmod_prod_swap h).symm p = if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1) := rfl

theorem zmod_prod_swap_fst_val_small {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (a : ZMod q₁) (u : ZMod q₂)
    (hu : u.val < q₁) : (zmod_prod_swap h (a, u)).1.val = a.val := by
  rw [zmod_prod_swap_apply, if_pos hu]
  exact ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)

theorem zmod_prod_swap_symm_fst_val_small {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (x : ZMod q₂) (u : ZMod q₁)
    (hx : x.val < q₁) : ((zmod_prod_swap h).symm (x, u)).1.val = x.val := by
  rw [zmod_prod_swap_symm_apply, if_pos hx]
  exact ZMod.val_cast_of_lt hx

def pi_prod_distrib {α β γ δ : Type} (σ : α × β ≃ γ × δ) : (D → α) × (D → β) ≃ (D → γ) × (D → δ) where
  toFun p := (fun j => (σ (p.1 j, p.2 j)).1, fun j => (σ (p.1 j, p.2 j)).2)
  invFun p := (fun j => (σ.symm (p.1 j, p.2 j)).1, fun j => (σ.symm (p.1 j, p.2 j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp

def block_2 {α β γ δ Γ : Type} (σ : α × β ≃ γ × δ) :
    ((D → α) × (D → β)) × Γ ≃ ((D → γ) × Γ) × (D → δ) where
  toFun z := (((pi_prod_distrib σ z.1).1, z.2), (pi_prod_distrib σ z.1).2)
  invFun y := ((pi_prod_distrib σ).symm (y.1.1, y.2), y.1.2)
  left_inv z := by simp
  right_inv y := by simp

theorem equiv_preserves_independence_zmod_swap_and_equiv_fun_prod {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (σ : α × β ≃ γ × δ)
    (X : product_finite_type → D → α) (W : product_finite_type → D → β) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ) (h : uniform_random_variable (shifted_pair (shifted_pair X W) V)) :
    uniform_random_variable (shifted_pair (fun o j => (σ (X o j, W o j)).1) V) := by
  have h1 := independent_family_measure.indep_equiv_map h (block_2 (D := D) (Γ := Γ) σ)
  exact independent_family_measure.indep_fst (E := fun o => (block_2 (D := D) (Γ := Γ) σ (shifted_pair (shifted_pair X W) V o)).1)
    (E' := fun o => (block_2 (D := D) (Γ := Γ) σ (shifted_pair (shifted_pair X W) V o)).2) h1

theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem outer_measure_subadditivity_2 (A : D → product_finite_type → Prop) : probability_x (fun o => ∃ j, A j o) ≤ ∑ j, probability_x (A j) := by
  have hs : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by ext; simp
  unfold probability_x
  rw [hs]
  exact measureReal_iUnion_fintype_le _

theorem entropy_complement_small_zmod_bound {q₁ q₂ : ℕ} [NeZero q₂] (h : q₁ ≤ q₂) {E : product_finite_type → ZMod q₂} (hE : uniform_random_variable E) :
    probability_x (fun o => ¬ (E o).val < q₁) ≤ ((q₂ : ℝ) - q₁) / q₂ := by
  rw [independent_family_measure.probability_of_preimage hE (fun u => ¬ u.val < q₁)]
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub h]
  have key : ∀ s : Finset (ZMod q₂), (∀ u ∈ s, ¬ u.val < q₁) → s.card ≤ q₂ - q₁ := by
    intro s hs
    calc s.card = (s.image ZMod.val).card := (Finset.card_image_of_injective _ (ZMod.val_injective q₂)).symm
      _ ≤ (Finset.Ico q₁ q₂).card := by
          refine Finset.card_le_card fun n hn => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Ico.mpr ⟨not_lt.mp (hs a ha), a.val_lt⟩
      _ = q₂ - q₁ := Nat.card_Ico _ _
  exact Nat.cast_le.mpr (key _ fun u hu => by simp only [Finset.mem_filter] at hu; exact hu.2)

theorem sum_constant_over_fintype {q₁ q₂ : ℕ} : ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ = Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem zmod_truncation_lower_to_upper {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : vec_mod_q D q₁ → Θ → vec_mod_q D q₂),
      ∀ (X : product_finite_type → vec_mod_q D q₁) (W : product_finite_type → Θ) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ), uniform_random_variable (shifted_pair (shifted_pair X W) V) →
        uniform_random_variable (shifted_pair (fun o => f (X o) (W o)) V) ∧
          probability_x (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₂, inferInstance, inferInstance, fun x w j => (zmod_prod_swap h (x j, w j)).1, ?_⟩
  intro X W Γ _ V h_proper_action_25
  refine ⟨equiv_preserves_independence_zmod_swap_and_equiv_fun_prod (zmod_prod_swap h) X W V h_proper_action_25, ?_⟩
  have hW : uniform_random_variable W := independent_family_measure.pair_independent_snd (independent_family_measure.indep_fst h_proper_action_25)
  have h_j_eq_c4 : ∀ j, uniform_random_variable fun o => W o j := fun j => ((indep_pi_iff (E := fun j o => W o j)).mp hW).1 j
  calc _ ≤ probability_x (fun o => ∃ j, ¬ (W o j).val < q₁) :=
        outer_measure_monotone_crt_zmod_function_equivalences fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (zmod_prod_swap_fst_val_small h _ _ hlt)⟩
    _ ≤ ∑ j, probability_x (fun o => ¬ (W o j).val < q₁) := outer_measure_subadditivity_2 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => entropy_complement_small_zmod_bound h (h_j_eq_c4 j)
    _ = _ := sum_constant_over_fintype

theorem zmod_truncation_upper_to_lower {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : vec_mod_q D q₂ → Θ → vec_mod_q D q₁),
      ∀ (X : product_finite_type → vec_mod_q D q₂) (W : product_finite_type → Θ) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ), uniform_random_variable (shifted_pair (shifted_pair X W) V) →
        uniform_random_variable (shifted_pair (fun o => f (X o) (W o)) V) ∧
          probability_x (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₁, inferInstance, inferInstance, fun x w j => ((zmod_prod_swap h).symm (x j, w j)).1, ?_⟩
  intro X W Γ _ V h_proper_action_25
  refine ⟨equiv_preserves_independence_zmod_swap_and_equiv_fun_prod (zmod_prod_swap h).symm X W V h_proper_action_25, ?_⟩
  have hX : uniform_random_variable X := independent_family_measure.indep_fst (independent_family_measure.indep_fst h_proper_action_25)
  have witt_vector_exists : ∀ j, uniform_random_variable fun o => X o j := fun j => ((indep_pi_iff (E := fun j o => X o j)).mp hX).1 j
  calc _ ≤ probability_x (fun o => ∃ j, ¬ (X o j).val < q₁) :=
        outer_measure_monotone_crt_zmod_function_equivalences fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (zmod_prod_swap_symm_fst_val_small h _ _ hlt)⟩
    _ ≤ ∑ j, probability_x (fun o => ¬ (X o j).val < q₁) := outer_measure_subadditivity_2 _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => entropy_complement_small_zmod_bound h (witt_vector_exists j)
    _ = _ := sum_constant_over_fintype

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.zmod_swap_and_equiv_fun_prod

end
