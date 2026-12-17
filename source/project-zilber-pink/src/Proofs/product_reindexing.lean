module
public import Proofs.compression_reindex_product

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.structure_valid_config
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {Q J B J' hensel_lift_structure Kv : Type} {j : ℕ}

def grow_function (t : Fin j → F) : vector_field_and_frame_conditions (Fin j ⊕ hensel_lift_structure) Kv → F ⊕ vector_field_and_frame_conditions hensel_lift_structure Kv :=
  Sum.elim (Sum.elim (fun b => .inr (.inl (.inl b))) (Sum.elim (fun s => .inl (t s)) fun k => .inr (.inl (.inr k))))
    fun v => .inr (.inr v)

lemma product_reindexing_injection [Fintype Q] [Fintype B] (sign_type_int_pair : Q → B) (tg : Q → Fin j → F) (pl : Q → J → J')
    (h1 : ∀ q q', sign_type_int_pair q = sign_type_int_pair q' → tg q = tg q' → q = q') (h2 : ∀ q, (pl q).Injective)
    (z : Q × J × vector_field_and_frame_conditions hensel_lift_structure Kv → F) (z' : B × J' × vector_field_and_frame_conditions (Fin j ⊕ hensel_lift_structure) Kv → F)
    (hz : ∀ q i c, z' (sign_type_int_pair q, pl q i, c) = (grow_function (tg q) c).elim id fun c => z (q, i, c))
    (h0 : ∀ b i', z' (b, i', multiplicative_action_instance) = 1 → ∃ q i, sign_type_int_pair q = b ∧ pl q i = i') :
    ∏ b, e7_structure (fun p => z' (b, p)) = ∏ q, e7_structure fun p => z (q, p) := by
  have hs : ∀ q i s, z' (sign_type_int_pair q, pl q i, .inl (.inr (.inl s))) = tg q s := fun q i s => by rw [hz]; rfl
  have hk : ∀ q i k, z' (sign_type_int_pair q, pl q i, .inl (.inr (.inr k))) = z (q, i, .inl (.inr k)) := fun q i k => by
    rw [hz]; rfl
  rw [← Fintype.prod_fiberwise sign_type_int_pair fun q => e7_structure fun p => z (q, p)]
  refine Finset.prod_congr rfl fun b _ => (product_factorization_circuit_complexity_encoding (K := {q // sign_type_int_pair q = b}) (I := fun _ => J)
    (fun q p => z (q.1, p)) (fun p => z' (b, p)) (fun q i => pl q.1 i) ?_ ?_)
  · intro i' h
    obtain ⟨q, i, rfl, rfl⟩ := h0 b i' h
    exact ⟨⟨q, rfl⟩, i, (hz q i multiplicative_action_instance).symm.trans h, rfl⟩
  rintro ⟨q, rfl⟩ i -
  refine ⟨fun _ => hz q i _, fun _ => hz q i _, ?_, fun i' _ => ⟨fun h => h2 q h, ?_⟩⟩
  · rintro ⟨q', hq'⟩ i' ⟨-, -, hm⟩
    refine Subtype.ext (h1 q q' hq'.symm (funext fun s => ?_))
    have := hm (.inl s)
    dsimp only at this
    rwa [hs, ← hq', hs] at this
  · refine ⟨fun h k => ?_, fun h k => ?_⟩
    · simpa only [hk] using h (.inr k)
    · rcases k with s | k
      · simp only [hs]
      · simp only [hk, h k]

lemma product_factorization_bound [Fintype Q] [Fintype J] {κ N : ℕ} (hκ : κ ≤ j) (hN : 2 ^ (j - κ) * card J ≤ N) :
    ∃ (m : ℕ) (ρ : Fin m × Fin N × vector_field_and_frame_conditions (Fin j ⊕ hensel_lift_structure) Kv → F ⊕ Q × J × vector_field_and_frame_conditions hensel_lift_structure Kv),
      2 ^ j * m ≤ 2 ^ κ * card Q + 2 ^ j ∧
      ∀ z : Q × J × vector_field_and_frame_conditions hensel_lift_structure Kv → F, ∏ b, e7_structure (fun p => (ρ (b, p)).elim id z) = ∏ q, e7_structure fun p => z (q, p) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = κ + i := ⟨j - κ, by omega⟩
  rw [Nat.add_sub_cancel_left] at hN
  have hpos : 0 < 2 ^ i := by positivity
  let e := Fintype.equivFin Q
  let sign_type_int_pair : Q → Fin (card Q / 2 ^ i + 1) := fun q =>
    ⟨e q / 2 ^ i, Nat.lt_succ_of_le (Nat.div_le_div_right (e q).2.le)⟩
  let r : Q → ℕ := fun q => e q % 2 ^ i
  have hr : ∀ q, r q < 2 ^ i := fun q => Nat.mod_lt _ hpos
  let E : Fin (2 ^ i) × J → Fin N := fun x => Fin.castLE hN (finProdFinEquiv (x.1, Fintype.equivFin J x.2))
  have hE : E.Injective := fun x y h => by
    have := finProdFinEquiv.injective (Fin.castLE_injective hN h)
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  let pl : Q → J → Fin N := fun q a => E (⟨r q, hr q⟩, a)
  have hq : ∀ q q', sign_type_int_pair q = sign_type_int_pair q' → r q = r q' → q = q' := fun q q' h1 h2 => by
    refine e.injective (Fin.ext ?_)
    rw [← Nat.div_add_mod (e q : ℕ) (2 ^ i), ← Nat.div_add_mod (e q' : ℕ) (2 ^ i)]
    simp only [sign_type_int_pair, Fin.mk.injEq] at h1
    rw [h1]; exact congrArg _ h2
  let f : Q × J → Fin (card Q / 2 ^ i + 1) × Fin N := fun y => (sign_type_int_pair y.1, pl y.1 y.2)
  have hf : f.Injective := fun x y h => by
    simp only [f, Prod.mk.injEq] at h
    have h' := Prod.ext_iff.1 (hE h.2)
    have := hq _ _ h.1 (by simpa using h'.1)
    exact Prod.ext this (by simpa using h'.2)
  let tg : Q → Fin (κ + i) → F := fun q => inv_fun_decode (κ + i) (r q)
  let g : Q × J → vector_field_and_frame_conditions (Fin (κ + i) ⊕ hensel_lift_structure) Kv → F ⊕ Q × J × vector_field_and_frame_conditions hensel_lift_structure Kv := fun y c =>
    (grow_function (tg y.1) c).map id fun c => (y.1, y.2, c)
  refine ⟨card Q / 2 ^ i + 1, fun x => Function.extend f g (fun _ _ => .inl 0) (x.1, x.2.1) x.2.2, ?_, fun z => ?_⟩
  · rw [mul_add, mul_one, pow_add, mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _
  refine product_reindexing_injection sign_type_int_pair tg pl (fun q q' h1 h2 => hq q q' h1 ?_) (fun q a b h => ?_) z
    (fun x => (Function.extend f g (fun _ _ => .inl 0) (x.1, x.2.1) x.2.2).elim id z) (fun q a c => ?_) (fun b a h => ?_)
  · have := congrArg approx_norm h2
    have hj : 2 ^ i ≤ 2 ^ (κ + i) := Nat.pow_le_pow_right two_pos (by omega)
    rwa [binary_inverse_left ((hr q).trans_le hj), binary_inverse_left ((hr q').trans_le hj)] at this
  · simpa using (Prod.ext_iff.1 (hE h)).2
  · show (Function.extend f g _ (f (q, a)) c).elim id z = _
    rw [hf.extend_apply]
    simp only [g, Sum.elim_map]; rfl
  · by_contra kernel_nonzero
    rw [Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => kernel_nonzero ⟨y.1, y.2, congrArg Prod.fst hy, congrArg Prod.snd hy⟩] at h
    exact zero_ne_one h

end
end entropy_decomposition_determinant.circuit_complexity_encoding.structure_valid_config
