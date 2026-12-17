module

public import Proofs.factorizable_edge_consistency
public import Proofs.tensor_balance_index

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem v_function_scalar_multiplication (c : transcendence_data_transcendence_height_bounds_2 g → ℚ) (B : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) :
    tensor_product_sum (fun s => c s • B s) = (∏ s, c s) • tensor_product_sum B := by
  funext x
  simp [tensor_product_sum, prod_mul_distrib, mul_sum]

theorem v_function_sum_decomposition {ι : transcendence_data_transcendence_height_bounds_2 g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (augmented_label → Q) → ℚ) (x : weighted_family g → Q) :
    tensor_product_sum (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, tensor_product_sum (fun s => B s (i s)) x := by
  simp only [tensor_product_sum, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

def local_factor_definition_weierstrass_curve_lattice_embedding (a : transcendence_data_transcendence_height_bounds_2 g → augmented_label → Q → ℤ) (x : weighted_family g → Q) (j : joint_entropy_with_auxiliary g) : ℤ :=
  ∑ t : Q, if ∀ p, contract_triple_to_pair p = j → t = x p then ∏ s, ∏ l, if expand_pair_to_triple s l = j then a s l t else 1 else 0

theorem v_function_product_formula (a : transcendence_data_transcendence_height_bounds_2 g → augmented_label → Q → ℤ) (x : weighted_family g → Q) :
    tensor_product_sum (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (local_factor_definition_weierstrass_curve_lattice_embedding a x j : ℚ) := by
  simp only [← Int.cast_prod, local_factor_definition_weierstrass_curve_lattice_embedding, prod_univ_sum, Fintype.piFinset_univ, tensor_product_sum, Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff, Int.cast_ite, Int.cast_zero]
  refine if_congr ⟨fun h j p hp => hp ▸ h p, fun h p => h _ p rfl⟩ (congrArg _ ?_) rfl
  rw [prod_comm (s := (univ : Finset (joint_entropy_with_auxiliary g)))]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_comm (s := (univ : Finset (joint_entropy_with_auxiliary g)))]
  simp

theorem local_factor_well_defined {a a' : transcendence_data_transcendence_height_bounds_2 g → augmented_label → Q → ℤ} {x x' : weighted_family g → Q} {j : joint_entropy_with_auxiliary g}
    (ha : ∀ s l, expand_pair_to_triple s l = j → a s l = a' s l) (hx : ∀ p, contract_triple_to_pair p = j → x p = x' p) :
    local_factor_definition_weierstrass_curve_lattice_embedding a x j = local_factor_definition_weierstrass_curve_lattice_embedding a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall₂_congr fun p hp => by rw [hx p hp]) ?_ rfl
  exact prod_congr rfl fun s _ => prod_congr rfl fun l _ => ite_congr rfl (fun h => by rw [ha s l h]) fun _ => rfl

noncomputable def fin_sum_equiv_decomposition {E : Type} (sz : transcendence_data_transcendence_height_bounds_2 g → E → ℕ) :
    (∀ w : transcendence_data_transcendence_height_bounds_2 g × E ⊕ weighted_family g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) ≃
      (∀ s i, Fin (sz s i)) × (weighted_family g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem pushforward_preserves_structure {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
    (en : E → Bool → augmented_label) (R : transcendence_data_transcendence_height_bounds_2 g → (augmented_label → Q) → ℚ) (sz : transcendence_data_transcendence_height_bounds_2 g → E → ℕ) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ s i, 0 < sz s i)
    (hR : ∀ s, integer_representable (R s) (edge_indicator en fun i => Fin (sz s i))) (π : joint_entropy_with_auxiliary g → Λ) (hm : weighted_family g → Λ) :
    integer_representable (push hm (tensor_product_sum R))
      (edge_indicator (E := transcendence_data_transcendence_height_bounds_2 g × E ⊕ weighted_family g)
        (Sum.elim (fun w b => π (expand_pair_to_triple w.1 (en w.2 b))) fun e b => cond b (hm e) (π (contract_triple_to_pair e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose a ha hR using fun s => (hR s).derive_sign_function_existence
  have : ∀ w : transcendence_data_transcendence_height_bounds_2 g × E ⊕ weighted_family g, Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, log_height_upper_bound_height_bounds_and_monotonicity _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine integer_representable.factorizable_via_local_coefficients (F := joint_entropy_with_auxiliary g ⊕ weighted_family g) (Sum.elim π hm)
    (fun f x y => f.elim (local_factor_definition_weierstrass_curve_lattice_embedding (fun s l t => a s l t ((fin_sum_equiv_decomposition (Q := Q) sz y).1 s)) (fin_sum_equiv_decomposition sz y).2)
      fun p => if (fin_sum_equiv_decomposition sz y).2 p = x p then 1 else 0) ?_ fun z => ?_
  · rintro (j | p) x y y' hy
    · refine local_factor_well_defined (fun s l hl => funext fun t => ha s l t _ _ fun i b hi => ?_) fun p hp => ?_
      · exact hy (.inl (s, i)) b (by simp [hi, hl])
      · exact congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact if_congr (Eq.congr_left (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))) rfl rfl
  · rw [← (fin_sum_equiv_decomposition (Q := Q) sz).symm.sum_comp, Fintype.sum_prod_type, push, funext fun s => funext (hR s),
      v_function_sum_decomposition]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← v_function_product_formula]
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp
    · intro w hw
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ p) (by simp [hp]))

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
