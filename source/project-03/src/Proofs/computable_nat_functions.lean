module
public import Proofs.torsion_height_sign_consistency

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

variable {α : Type*} [Primcodable α]

private theorem primrec_two_nat_pow_exponential_and_computability_lemmas : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_nat_factorial_exponential_and_computability_lemmas : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_add_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_mul_height_and_lattice_definitions {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow_of_computable {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_two_nat_pow_exponential_and_computability_lemmas.to_comp.comp hf hg

private theorem computable_factorial_height_and_lattice_definitions_3 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial_exponential_and_computability_lemmas.to_comp.comp hf

private theorem computable_finset_sup_of_computable {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computable_composition_quaternary {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {f₁ f₂ f₃ f₄ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂)
    (h₃ : Computable f₃) (h₄ : Computable f₄) :
    Computable fun a => A (f₁ a) (f₂ a) (f₃ a) (f₄ a) :=
  hA.comp (h₁.pair (h₂.pair (h₃.pair h₄)))

private theorem computable_composition_binary {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2)
    {f₁ f₂ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂) :
    Computable fun a => C (f₁ a) (f₂ a) :=
  hC.comp (h₁.pair h₂)

private theorem computable_bound_d_h {d h : α → ℕ} (hd : Computable d)
    (hh : Computable h) :
    Computable fun a => bound_d_h (d a) (h a) := by
  unfold bound_d_h
  exact computable_mul_height_and_lattice_definitions (.const 2) (computable_nat_pow_of_computable (.const 3)
    (computable_mul_height_and_lattice_definitions hd (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 4) hh) (.const 1))))

private theorem computable_of_computable_exponential_and_computability_lemmas_2 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => poly_bound_d (d a) := by
  unfold poly_bound_d
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 4) (computable_nat_pow_of_computable hd (.const 2)))
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions (computable_nat_pow_of_computable (.const 2)
      (computable_add_height_and_lattice_definitions hd (.const 2))) (.const 1)) (computable_add_height_and_lattice_definitions hd (.const 1)))

private theorem computable_of_computable_exponential_and_computability_lemmas_3 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => degree_bound_n_d_h (n a) (d a) (h a) := by
  have hL := computable_of_computable_exponential_and_computability_lemmas_2 hd
  unfold degree_bound_n_d_h
  exact computable_add_height_and_lattice_definitions (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions
    (computable_mul_height_and_lattice_definitions hn hh) hL) (computable_mul_height_and_lattice_definitions (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem computable_of_computable_exponential_and_computability_lemmas_4 {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => factorial_power_bound_height_and_lattice_definitions_2 (n a) (b a) := by
  unfold factorial_power_bound_height_and_lattice_definitions_2
  exact computable_mul_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hn) (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hb (.const 1)) hn)

private theorem computable_binary_op_n_k {n k : α → ℕ} (hn : Computable n) (hk : Computable k) :
    Computable fun a => coefficient_bound_n_k (n a) (k a) := by
  unfold coefficient_bound_n_k
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 16)
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hn (.const 1)) (.const 2)))
    (computable_nat_pow_of_computable hk (.const 4))

private theorem computable_ternary_op_n_k_kappa {n k κ : α → ℕ} (hn : Computable n)
    (hk : Computable k) (hκ : Computable κ) :
    Computable fun a => exponential_bound_n_k_kappa (n a) (k a) (κ a) := by
  have hR := computable_binary_op_n_k hn hk
  unfold exponential_bound_n_k_kappa
  exact computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 4) hκ)
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hR) (.const 1)) hn))
    (.const 1)

private theorem computable_of_computable_exponential_and_computability_lemmas_5 {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => linear_bound_s_D0 (s a) (D a) := by
  unfold linear_bound_s_D0
  exact computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hs) hD) (.const 1)

private theorem computable_of_computable_exponential_and_computability_lemmas_6 {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => bound_s_D0 (s a) (D a) := by
  unfold bound_s_D0
  exact computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hs (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hs) hD) (computable_mul_height_and_lattice_definitions (.const 2) hD))
    (.const 1))) (.const 1)) (computable_add_height_and_lattice_definitions hs (.const 1))

private theorem computable_of_computable_exponential_and_computability_lemmas_7 {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => bound_s_m_D0_h (s a) (m a) (D a) (h a) := by
  have hT := computable_of_computable_exponential_and_computability_lemmas_6 hs hD
  unfold bound_s_m_D0_h
  exact computable_mul_height_and_lattice_definitions hm (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hm (.const 1)) hT)
    (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hT (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem computable_composition_ntk {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => bound_N_T_hA (N a) (T a) (h a) := by
  unfold bound_N_T_hA
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hN)
    (computable_nat_pow_of_computable (computable_add_height_and_lattice_definitions hT (.const 2)) hN))
    (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hN hh) (.const 1))

private theorem computable_five_arg_op_d_s_m_D_h {d s m D h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hh : Computable h) :
    Computable fun a => bound_d_s_m_D0_h (d a) (s a) (m a) (D a) (h a) := by
  have hB := computable_of_computable_exponential_and_computability_lemmas_5 hs hD
  have hN : Computable fun a => (2 * linear_bound_s_D0 (s a) (D a)) ^ s a :=
    computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions (.const 2) hB) hs
  have det_bound_divisibility := computable_composition_ntk hN (computable_of_computable_exponential_and_computability_lemmas_6 hs hD)
    (computable_of_computable_exponential_and_computability_lemmas_7 hs hm hD hh)
  unfold bound_d_s_m_D0_h
  exact computable_mul_height_and_lattice_definitions (computable_add_height_and_lattice_definitions hN (.const 1)) (computable_nat_pow_of_computable (.const 3)
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hd) det_bound_divisibility))

private theorem computable_composition_single_arg {d : α → ℕ} (hd : Computable d) :
    Computable fun a => power_2d_d_plus_1 (d a) := by
  unfold power_2d_d_plus_1
  exact computable_nat_pow_of_computable (computable_mul_height_and_lattice_definitions (.const 2) hd) (computable_add_height_and_lattice_definitions hd (.const 1))

private theorem computable_binary_op_k_H {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun a => bound_k_H (k a) (H a) := by
  unfold bound_k_H
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 8) (computable_nat_pow_of_computable hk (.const 3)))
    (computable_add_height_and_lattice_definitions hH (.const 1))

private theorem computable_ternary_op_k_H_d {k H d : α → ℕ} (hk : Computable k) (hH : Computable H)
    (hd : Computable d) : Computable fun a => bound_k_H_d (k a) (H a) (d a) := by
  have h₁ := computable_binary_op_k_H hk hH
  have h₂ := computable_composition_single_arg hd
  unfold bound_k_H_d
  exact computable_mul_height_and_lattice_definitions hk (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions h₁ (computable_mul_height_and_lattice_definitions h₂ hH)) (.const 1))

private theorem computable_ternary_op_n_d_h {n d h : α → ℕ} (hn : Computable n) (hd : Computable d)
    (hh : Computable h) : Computable fun a => bound_n_d_h (n a) (d a) (h a) := by
  have hL := computable_composition_single_arg hd
  have hν : Computable fun a => 2 * h a * power_2d_d_plus_1 (d a) :=
    computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * power_2d_d_plus_1 (d a) + 2 :=
    computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hh) hν) (.const 2)
  have hδ := computable_five_arg_op_d_s_m_D_h hd hn (computable_mul_height_and_lattice_definitions (.const 2) hn)
    (computable_of_computable_exponential_and_computability_lemmas_4 hn (computable_of_computable_exponential_and_computability_lemmas_3 hn hd hν)) hc
  have hk : Computable fun a => 2 * n a * 3 ^ (d a * (2 * h a + 2 * h a * power_2d_d_plus_1 (d a) + 2)) *
      bound_d_s_m_D0_h (d a) (n a) (2 * n a)
        (factorial_power_bound_height_and_lattice_definitions_2 (n a) (degree_bound_n_d_h (n a) (d a) (2 * h a * power_2d_d_plus_1 (d a))))
        (2 * h a + 2 * h a * power_2d_d_plus_1 (d a) + 2) + 1 :=
    computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hn)
      (computable_nat_pow_of_computable (.const 3) (computable_mul_height_and_lattice_definitions hd hc))) hδ) (.const 1)
  have hR := computable_binary_op_n_k hn hk
  have hW := computable_ternary_op_n_k_kappa hn hk (computable_nat_pow_of_computable (.const 3)
    (computable_mul_height_and_lattice_definitions hd (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hn hR) hν)
      (.const 1))))
  unfold bound_n_d_h
  exact computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hL) (computable_add_height_and_lattice_definitions hW (.const 2))

private theorem computable_parametrized_op {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {n d h D : α → ℕ} (hn : Computable n) (hd : Computable d) (hh : Computable h)
    (hD : Computable D) : Computable fun a => bound_A_n_d_h_D A (n a) (d a) (h a) (D a) := by
  have hG := computable_bound_d_h hd hh
  have hsup : Computable fun a => (Finset.range (n a + 1)).sup
      (fun n' => A n' 0 (d a) (2 * bound_d_h (d a) (h a) * n a * h a)) := by
    refine computable_finset_sup_of_computable (computable_add_height_and_lattice_definitions hn (.const 1)) ?_
    have hn' : Computable fun p : α × ℕ => n p.1 := hn.comp .fst
    have hd' : Computable fun p : α × ℕ => d p.1 := hd.comp .fst
    have hh' : Computable fun p : α × ℕ => h p.1 := hh.comp .fst
    have hG' : Computable fun p : α × ℕ => bound_d_h (d p.1) (h p.1) := hG.comp .fst
    exact computable_composition_quaternary hA .snd (.const 0) hd'
      (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hG') hn') hh')
  unfold bound_A_n_d_h_D
  exact computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions hsup (computable_add_height_and_lattice_definitions (computable_add_height_and_lattice_definitions
    (.const 1) (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hn) hh)) hD))
    (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hG)
      (computable_add_height_and_lattice_definitions hn (computable_mul_height_and_lattice_definitions (computable_mul_height_and_lattice_definitions (.const 2) hd) hh))))
    (.const 1)

private theorem computable_nested_parametrized_op
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun p : (α × ℕ) × ℕ => bound_A_n_d_h_D A p.2 p.1.2
      (bound_k_H_d (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) := by
  have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
    hk.comp (Computable.fst.comp .fst)
  have h_apply_10 : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
    hH.comp (Computable.fst.comp .fst)
  have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
  exact computable_parametrized_op hA .snd hd (computable_ternary_op_k_H_d hk' h_apply_10 hd)
    (computable_mul_height_and_lattice_definitions (computable_composition_binary hC hk' hd)
      (computable_add_height_and_lattice_definitions (.const 1) (computable_mul_height_and_lattice_definitions hk' h_apply_10)))

private theorem computable_combined_op_A_C_k_H
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => sup_bound_A_C_k_H A C (k a) (H a) := by
  have iterated_ultrafilter_prod : Computable fun p : α × ℕ => power_2d_d_plus_1 p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => bound_A_n_d_h_D A n p.2
        (bound_k_H_d (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1))) + 1) :=
    computable_mul_height_and_lattice_definitions (computable_composition_single_arg .snd)
      (computable_add_height_and_lattice_definitions (computable_finset_sup_of_computable (computable_add_height_and_lattice_definitions (hk.comp .fst)
        (.const 1)) (computable_nested_parametrized_op hA hC hk hH)) (.const 1))
  unfold sup_bound_A_C_k_H
  exact computable_finset_sup_of_computable (computable_add_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hk) (.const 1)) iterated_ultrafilter_prod

private theorem computable_composed_function_A_C_k_H
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => sup_bound_A_C_k_H_with_extra A C (k a) (H a) := by
  have log_height_bound_2 : Computable fun p : (α × ℕ) × ℕ => bound_A_n_d_h_D A p.2 p.1.2
      (bound_k_H_d (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) +
      bound_n_d_h p.2 p.1.2 (bound_k_H_d (k p.1.1) (H p.1.1) p.1.2) := by
    have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
      hk.comp (Computable.fst.comp .fst)
    have h_apply_10 : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
      hH.comp (Computable.fst.comp .fst)
    have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
    exact computable_add_height_and_lattice_definitions (computable_nested_parametrized_op hA hC hk hH)
      (computable_ternary_op_n_d_h .snd hd (computable_ternary_op_k_H_d hk' h_apply_10 hd))
  have iterated_ultrafilter_prod : Computable fun p : α × ℕ => power_2d_d_plus_1 p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => bound_A_n_d_h_D A n p.2
        (bound_k_H_d (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1)) +
        bound_n_d_h n p.2 (bound_k_H_d (k p.1) (H p.1) p.2)) + 1) :=
    computable_mul_height_and_lattice_definitions (computable_composition_single_arg .snd)
      (computable_add_height_and_lattice_definitions (computable_finset_sup_of_computable (computable_add_height_and_lattice_definitions (hk.comp .fst)
        (.const 1)) log_height_bound_2) (.const 1))
  unfold sup_bound_A_C_k_H_with_extra
  exact computable_finset_sup_of_computable (computable_add_height_and_lattice_definitions (computable_factorial_height_and_lattice_definitions_3 hk) (.const 1)) iterated_ultrafilter_prod

theorem computability_of_binary_functions_derived : computability_of_two_binary_functions := by
  intro A C hA hC
  have hA' := hA.of_eq fun q : ℕ × ℕ × ℕ × ℕ =>
    show A q = A (q.1, q.2.1, q.2.2.1, q.2.2.2) from rfl
  have hC' := hC.of_eq fun q : ℕ × ℕ => show C q = C (q.1, q.2) from rfl
  exact ⟨computable_combined_op_A_C_k_H (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd,
    computable_composed_function_A_C_k_H (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
