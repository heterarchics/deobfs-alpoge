module

public import Proofs.spectral_approximation_main
public import Proofs.field_encoding_injectivity
public import Proofs.field_decoding_density

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_zmod_function_equivalences
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

def decode_equiv {ι D : Type} (q : ι → ℕ) (a b : ℕ) :
    ((∀ i : ι, vec_mod_q D (q i)) × ((ι → vec_mod_q D a) × (ι → vec_mod_q D b))) ≃
      ((∀ i : ι, vec_mod_q D (q i)) × ((ι → vec_mod_q D a) × (ι → vec_mod_q D b))) where
  toFun z := (fun i => z.1 i - fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  invFun z := (fun i => z.1 i + fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem independence_add_right {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q : ι → ℕ}
    [∀ i, NeZero (q i)] {a b : ℕ} [NeZero a] [NeZero b] (X : ∀ i, product_finite_type → vec_mod_q D (q i)) (Dg : ∀ i, product_finite_type → vec_mod_q D a)
    (H : ∀ i, product_finite_type → vec_mod_q D b)
    (h : uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => Dg i ω), (fun i : ι => H i ω)))) :
    uniform_random_variable (shifted_pair (fun ω (i : ι) => X i ω - fun j => (((Dg i ω j).val : ℕ) : ZMod (q i)))
      (shifted_pair (fun ω (i : ι) => Dg i ω) (fun ω (i : ι) => H i ω))) :=
  independent_family_measure.indep_equiv_map h (decode_equiv q a b)

def tensor_decomposition_constrained (a b N : ℕ) (z : ZMod a × ZMod b) : ZMod N := (((z.1.val + a * z.2.val : ℕ)) : ZMod N)

theorem crt_combine_bijective {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : Function.Bijective (tensor_decomposition_constrained a b N) := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hlt : ∀ z : ZMod a × ZMod b, z.1.val + a * z.2.val < a * b := by
    intro z
    have h1 := ZMod.val_lt z.1
    have h2 := ZMod.val_lt z.2
    calc z.1.val + a * z.2.val < a + a * z.2.val := by omega
      _ = a * (z.2.val + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ (by omega)
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  have hinj : Function.Injective (tensor_decomposition_constrained a b (a * b)) := by
    intro z z' h
    have h' : z.1.val + a * z.2.val = z'.1.val + a * z'.2.val := by
      have := congrArg ZMod.val h
      simp only [tensor_decomposition_constrained, ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (hlt z), Nat.mod_eq_of_lt (hlt z')] at this
    have hm := congrArg (· % a) h'
    have hd := congrArg (· / a) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at hd
    exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ hd)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

def zmod_pow_one_equiv_zmod {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : ZMod a × ZMod b ≃ ZMod N :=
  Equiv.ofBijective _ (crt_combine_bijective hN)

def crt_reindex_equiv {ι D : Type} (q : ι → ℕ) {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) :
    ((∀ i : ι, vec_mod_q D (q i)) × ((ι → vec_mod_q D a) × (ι → vec_mod_q D b))) ≃
      ((ι → vec_mod_q D N) × (∀ i : ι, vec_mod_q D (q i))) where
  toFun z := (fun i j => zmod_pow_one_equiv_zmod hN (z.2.1 i j, z.2.2 i j), z.1)
  invFun y := (y.2, (fun i j => ((zmod_pow_one_equiv_zmod hN).symm (y.1 i j)).1, fun i j => ((zmod_pow_one_equiv_zmod hN).symm (y.1 i j)).2))
  left_inv z := by ext <;> simp
  right_inv y := by ext <;> simp

def swap_zmod_function_equiv {ι D : Type} (q : ι → ℕ) (N : ℕ) :
    ((ι → vec_mod_q D N) × (∀ i : ι, vec_mod_q D (q i))) ≃ ((∀ i : ι, vec_mod_q D (q i)) × (ι → vec_mod_q D N)) where
  toFun y := (y.2, fun i j => y.1 i j + (((y.2 i j).val : ℕ) : ZMod N))
  invFun z := (fun i j => z.2 i j - (((z.1 i j).val : ℕ) : ZMod N), z.1)
  left_inv y := by ext <;> simp
  right_inv z := by ext <;> simp

theorem basis_repr_roundtrip_crt_zmod_function_equivalences {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : vec_mod_q D q) (j : D) : basis_repr_to_zmod b q (lift_vec_to_O b x) j = x j := by
  rw [additive_combinatorics_sieve.Field.coeff_reduction_divisor b x]

theorem norm_bound_by_q {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n]
    (x : vec_mod_q D n) : basis_repr_max_nat_abs b (lift_vec_to_O b x) ≤ n := by
  unfold basis_repr_max_nat_abs
  refine Finset.sup_le fun j _ => ?_
  rw [additive_combinatorics_sieve.Field.basis_repr_rounding, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem crt_lift_discrepancy_bound {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Y : product_finite_type → (α : σ) → vec_mod_q D (N α)} {X' : product_finite_type → (α : σ) → vec_mod_q D (q α)} (h : uniform_random_variable (shifted_pair Y X')) (α : σ) :
    probability_x (fun o => lift_vec_to_O b (fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α))) ≠ lift_vec_to_O b (Y o α) + lift_vec_to_O b (X' o α)) ≤
      Fintype.card D * q α / N α := by
  obtain ⟨log_height_nonneg, -, h_prob_indep_13⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  have h_decomp_14 : uniform_random_variable fun o => Y o α := ((indep_pi_iff (E := fun α o => Y o α)).1 log_height_nonneg).1 α
  have h_ae_linear : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun o => Y o α) (fun o => lift_vec_to_O b (X' o α)) :=
    h_prob_indep_13.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := additive_combinatorics_sieve.Field.lift_carry_failure_bound b h_decomp_14 h_ae_linear (B := q α) fun o => norm_bound_by_q b (X' o α)
  have e : ∀ o, add_basis_repr_to_zmod b (Y o α) (lift_vec_to_O b (X' o α)) = fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α)) := by
    intro o
    funext j
    simp [add_basis_repr_to_zmod, basis_repr_to_zmod, additive_combinatorics_sieve.Field.basis_repr_rounding]
  simp only [e] at hw
  exact_mod_cast hw

theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono (fun o ho => h o ho)

theorem outer_measure_union_le_add {A B : product_finite_type → Prop} {a c : ℝ} (ha : probability_x A ≤ a) (hc : probability_x B ≤ c) :
    probability_x (fun o => A o ∨ B o) ≤ a + c := by
  have h : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B := by
    simp only [probability_x, Set.setOf_or]
    exact measureReal_union_le _ _
  linarith

theorem zmod_val_cast_compat_crt_zmod_function_equivalences {m N : ℕ} [NeZero N] (hm : m ∣ N) (n : ℕ) :
    ((((n : ZMod N).val : ℕ) : ℤ) : ZMod m) = (n : ZMod m) := by
  rw [Int.cast_natCast, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd n hm

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_zmod_function_equivalences

end
