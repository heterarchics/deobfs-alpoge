module

public import Proofs.encoding_span_realization
public import Proofs.tensor_balance_index

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem v_function_scalar_multiplication (c : dense_embedding_data g → ℚ) (B : dense_embedding_data g → (augmented_label → Q) → ℚ) :
    tensor_product_sum (fun s => c s • B s) = (∏ s, c s) • tensor_product_sum B := by
  funext x
  simp [tensor_product_sum, prod_mul_distrib, mul_sum]

theorem sum_product_swap_weierstrass_curve_lattice_embedding {ι : dense_embedding_data g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (augmented_label → Q) → ℚ)
    (x : weighted_family g → Q) :
    tensor_product_sum (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, tensor_product_sum (fun s => B s (i s)) x := by
  simp only [tensor_product_sum, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

def local_factor_definition_weierstrass_curve_lattice_embedding (a : dense_embedding_data g → augmented_label → Q → ℤ) (x : weighted_family g → Q) (j : joint_entropy_with_auxiliary g) : ℤ :=
  ∑ t : Q, if ∀ p, contract_triple_to_pair p = j → t = x p then ∏ s, ∏ l, if expand_pair_to_triple s l = j then a s l t else 1 else 0

theorem product_of_products (a : dense_embedding_data g → augmented_label → Q → ℤ) (x : weighted_family g → Q) :
    tensor_product_sum (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (local_factor_definition_weierstrass_curve_lattice_embedding a x j : ℚ) := by
  simp only [local_factor_definition_weierstrass_curve_lattice_embedding, Int.cast_sum, Int.cast_ite, Int.cast_prod, Int.cast_one, Int.cast_zero,
    prod_univ_sum, Fintype.piFinset_univ, prod_ite_zero, tensor_product_sum]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  · exact propext ⟨fun h j _ p hp => hp ▸ h p, fun h p => h _ (mem_univ _) p rfl⟩
  · simp [prod_comm (s := (univ : Finset (joint_entropy_with_auxiliary g)))]

theorem congruence_weierstrass_curve_lattice_embedding {a a' : dense_embedding_data g → augmented_label → Q → ℤ} {x x' : weighted_family g → Q} {j : joint_entropy_with_auxiliary g}
    (ha : ∀ s l, expand_pair_to_triple s l = j → a s l = a' s l) (hx : ∀ p, contract_triple_to_pair p = j → x p = x' p) :
    local_factor_definition_weierstrass_curve_lattice_embedding a x j = local_factor_definition_weierstrass_curve_lattice_embedding a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall_congr' fun p => forall_congr' fun hp => by
    rw [hx p hp]) (prod_congr rfl fun s _ => prod_congr rfl fun l _ => ?_) rfl
  split_ifs with h <;> simp [ha s l, h]

noncomputable def fin_sum_equiv_weierstrass_curve_lattice_embedding {E : Type} (sz : dense_embedding_data g → E → ℕ) :
    (∀ w : dense_embedding_data g × E ⊕ weighted_family g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w))
      ≃ (∀ s i, Fin (sz s i)) × (weighted_family g → Q) where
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

theorem push_preserves {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E]
    [DecidableEq E] (en : E → Bool → augmented_label) (R : dense_embedding_data g → (augmented_label → Q) → ℚ) (sz : dense_embedding_data g → E → ℕ)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ s i, 0 < sz s i) (hR : ∀ s, integer_factorizable (R s) (edge_indicator en fun i => Fin (sz s i)))
    (π : joint_entropy_with_auxiliary g → Λ) (hm : weighted_family g → Λ) :
    integer_factorizable (push hm (tensor_product_sum R))
      (edge_indicator (E := dense_embedding_data g × E ⊕ weighted_family g)
        (Sum.elim (fun w b => π (expand_pair_to_triple w.1 (en w.2 b))) fun e b => cond b (hm e) (π (contract_triple_to_pair e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  have : ∀ w : dense_embedding_data g × E ⊕ weighted_family g,
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, log_height_upper_bound_height_bounds_and_monotonicity _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  choose a ha hR using fun s => (hR s).existence_of_K_n
  refine integer_factorizable.local_integer_realization (Sum.elim π hm)
    (Sum.elim (fun j _ y => local_factor_definition_weierstrass_curve_lattice_embedding (fun s l t => a s l t ((fin_sum_equiv_weierstrass_curve_lattice_embedding sz y).1 s))
      (fin_sum_equiv_weierstrass_curve_lattice_embedding sz y).2 j) fun p x y => if (fin_sum_equiv_weierstrass_curve_lattice_embedding sz y).2 p = x p then 1 else 0) ?_ ?_
  · rintro (j | p) x y y' hy
    · exact congruence_weierstrass_curve_lattice_embedding (fun s l hl => funext fun t => ha s l t _ _ fun i b hi =>
        hy (.inl (s, i)) b (by simp [hi, hl]))
        fun p hp => congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · simp only [Sum.elim_inr]
      rw [show (fin_sum_equiv_weierstrass_curve_lattice_embedding sz y).2 p = (fin_sum_equiv_weierstrass_curve_lattice_embedding sz y').2 p from
        congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl)]
  · intro z
    rw [← (fin_sum_equiv_weierstrass_curve_lattice_embedding sz).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
    rw [show R = fun s x => ∑ y, ∏ l, (a s l (x l) y : ℚ) from funext fun s => funext (hR s),
      push, sum_product_swap_weierstrass_curve_lattice_embedding]
    refine sum_congr rfl fun Y_sum_component _ => ?_
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp [product_of_products (fun s l t => a s l t (Y_sum_component s))]
    · intro idempotent_commutes_with_ad hxe
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hxe
      rw [prod_eq_zero (mem_univ p) (by simp [hp]), mul_zero]

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
