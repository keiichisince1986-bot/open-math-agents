import OMAStatements.S_oeis_a323288

open OMA.S_oeis_a323288 in
theorem OMA.A323288.twice_lt : ∀ M : List ℕ, (∀ d ∈ M, d < 5) →
    2 * Nat.ofDigits 10 M < 10 ^ M.length
  | [], _ => by simp
  | a :: M, h => by
    have ha := h a (by simp)
    have ih := OMA.A323288.twice_lt M (fun d hd => h d (by simp [hd]))
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

theorem OMA.A323288.val3 (L T H : List ℕ) :
    Nat.ofDigits 10 (L ++ T ++ H) =
      Nat.ofDigits 10 L + 10 ^ L.length * (Nat.ofDigits 10 T + 10 ^ T.length * Nat.ofDigits 10 H) := by
  rw [Nat.ofDigits_append, Nat.ofDigits_append, List.length_append, pow_add]
  ring

theorem OMA.A323288.len_le {t k : ℕ} (h : t < 10 ^ k) : (Nat.digits 10 t).length ≤ k :=
  (Nat.digits_length_le_iff (by norm_num) t).2 h

/-- Bound valid for every doubling or halving step. -/
theorem OMA.A323288.boundA (n : ℕ) (L M H : List ℕ) (hd : Nat.digits 10 n = L ++ M ++ H) (t : ℕ)
    (ht : t = 2 * Nat.ofDigits 10 M ∨ (Even (Nat.ofDigits 10 M) ∧ t = Nat.ofDigits 10 M / 2)) :
    Nat.ofDigits 10 (L ++ Nat.digits 10 t ++ H) ≤
      2 * (Nat.ofDigits 10 L + 10 ^ L.length * Nat.ofDigits 10 M) +
        10 ^ (L.length + M.length + 1) * Nat.ofDigits 10 H := by
  have hM : ∀ x ∈ M, x < 10 := fun x hx =>
    Nat.digits_lt_base (m := n) (by norm_num) (by rw [hd]; simp [hx])
  have hs := Nat.ofDigits_lt_base_pow_length (b := 10) (by norm_num) hM
  have ht2 : t ≤ 2 * Nat.ofDigits 10 M := by rcases ht with h | ⟨_, h⟩ <;> omega
  have hlt : t < 10 ^ (M.length + 1) := by rw [pow_succ]; omega
  have hlen := OMA.A323288.len_le hlt
  rw [OMA.A323288.val3, Nat.ofDigits_digits]
  have h1 : 10 ^ (Nat.digits 10 t).length ≤ 10 ^ (M.length + 1) :=
    Nat.pow_le_pow_right (by norm_num) hlen
  have h2 : 10 ^ L.length * (t + 10 ^ (Nat.digits 10 t).length * Nat.ofDigits 10 H) ≤
      10 ^ L.length * (2 * Nat.ofDigits 10 M + 10 ^ (M.length + 1) * Nat.ofDigits 10 H) := by
    gcongr
  have h3 : 10 ^ (L.length + M.length + 1) = 10 ^ L.length * 10 ^ (M.length + 1) := by
    rw [← pow_add]; ring_nf
  rw [h3]
  nlinarith [h2, Nat.zero_le (Nat.ofDigits 10 L)]

/-- Bound for a step whose substring has no carry when doubled. -/
theorem OMA.A323288.boundB (n : ℕ) (L M H : List ℕ) (hd : Nat.digits 10 n = L ++ M ++ H) (t : ℕ)
    (ht : t = 2 * Nat.ofDigits 10 M ∨ (Even (Nat.ofDigits 10 M) ∧ t = Nat.ofDigits 10 M / 2))
    (hsmall : 2 * Nat.ofDigits 10 M < 10 ^ M.length) :
    Nat.ofDigits 10 (L ++ Nat.digits 10 t ++ H) ≤ 2 * n := by
  have hn : n = Nat.ofDigits 10 L + 10 ^ L.length *
      (Nat.ofDigits 10 M + 10 ^ M.length * Nat.ofDigits 10 H) := by
    rw [← OMA.A323288.val3, ← hd, Nat.ofDigits_digits]
  have ht2 : t ≤ 2 * Nat.ofDigits 10 M := by rcases ht with h | ⟨_, h⟩ <;> omega
  have hlen := OMA.A323288.len_le (show t < 10 ^ M.length by omega)
  rw [OMA.A323288.val3, Nat.ofDigits_digits]
  have h1 : 10 ^ (Nat.digits 10 t).length ≤ 10 ^ M.length :=
    Nat.pow_le_pow_right (by norm_num) hlen
  have h2 : 10 ^ L.length * (t + 10 ^ (Nat.digits 10 t).length * Nat.ofDigits 10 H) ≤
      10 ^ L.length * (2 * Nat.ofDigits 10 M + 10 ^ M.length * Nat.ofDigits 10 H) := by
    gcongr
  rw [hn]
  nlinarith [h2, Nat.zero_le (Nat.ofDigits 10 L),
    Nat.zero_le (10 ^ L.length * (10 ^ M.length * Nat.ofDigits 10 H))]

open OMA.S_oeis_a323288 in
theorem OMA.solution : type_of% @OMA.S_oeis_a323288.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  -- every element of `step n` other than `n` comes from some decomposition
  have hstep : ∀ m ∈ step n, m = n ∨ ∃ L M H : List ℕ, Nat.digits 10 n = L ++ M ++ H ∧ ∃ t : ℕ,
      (t = 2 * Nat.ofDigits 10 M ∨ (Even (Nat.ofDigits 10 M) ∧ t = Nat.ofDigits 10 M / 2)) ∧
      m = Nat.ofDigits 10 (L ++ Nat.digits 10 t ++ H) := by
    intro m hm
    rcases hm with h | ⟨L, M, H, hd, -, -, t, ht, hm⟩
    · exact Or.inl h
    · exact Or.inr ⟨L, M, H, hd, t, ht, hm⟩
  refine ⟨fun hall => ?_, fun L0 H0 d hd0 hL0 hd5 => ?_⟩
  · -- no digit ≥ 5
    apply IsGreatest.csSup_eq
    refine ⟨Or.inr ⟨[], Nat.digits 10 n, [], by simp, ?_, ?_, 2 * n, ?_, ?_⟩, ?_⟩
    · exact Nat.digits_ne_nil_iff_ne_zero.2 hn0
    · rw [List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.2 hn0)]
      simpa using Nat.getLast_digit_ne_zero 10 hn0
    · left; rw [Nat.ofDigits_digits]
    · simp [Nat.ofDigits_digits]
    · intro m hm
      rcases hstep m hm with h | ⟨L, M, H, hd, t, ht, rfl⟩
      · omega
      · apply OMA.A323288.boundB n L M H hd t ht
        apply OMA.A323288.twice_lt
        intro x hx
        exact hall x (by rw [hd]; simp [hx])
  · -- `d` is the last digit ≥ 5
    have hdig : Nat.digits 10 n = (L0 ++ [d]) ++ H0 := by simp [hd0]
    have hdlt : d < 10 := Nat.digits_lt_base (m := n) (by norm_num) (by rw [hd0]; simp)
    have hw0lt : Nat.ofDigits 10 (L0 ++ [d]) < 10 ^ (L0.length + 1) := by
      have := Nat.ofDigits_lt_base_pow_length (b := 10) (l := L0 ++ [d]) (by norm_num)
        (fun x hx => Nat.digits_lt_base (m := n) (by norm_num) (by rw [hdig]; exact List.mem_append_left _ hx))
      simpa using this
    have hw0eq : Nat.ofDigits 10 (L0 ++ [d]) = Nat.ofDigits 10 L0 + 10 ^ L0.length * d := by
      rw [Nat.ofDigits_append]; simp
    have hn : n = Nat.ofDigits 10 (L0 ++ [d]) + 10 ^ (L0.length + 1) * Nat.ofDigits 10 H0 := by
      conv_lhs => rw [← Nat.ofDigits_digits 10 n, hdig, Nat.ofDigits_append]
      simp
    generalize hw0 : Nat.ofDigits 10 (L0 ++ [d]) = w0 at hw0lt hw0eq hn
    generalize hh0 : Nat.ofDigits 10 H0 = h0 at hn
    generalize he0 : L0.length + 1 = e0 at hw0lt hn
    have hw0ge : 10 ^ e0 ≤ 2 * w0 := by
      have h5 : 10 ^ L0.length * 5 ≤ 10 ^ L0.length * d := Nat.mul_le_mul_left _ hd5
      rw [← he0, pow_succ]; omega
    have hlen2 : (Nat.digits 10 (2 * w0)).length = e0 + 1 := by
      apply le_antisymm
      · apply OMA.A323288.len_le; rw [pow_succ]; omega
      · by_contra hc
        have := (Nat.digits_length_le_iff (b := 10) (k := e0) (by norm_num) (2 * w0)).1 (by omega)
        omega
    have hv : Nat.ofDigits 10 (Nat.digits 10 (2 * w0) ++ H0) = 2 * w0 + 10 ^ (e0 + 1) * h0 := by
      rw [Nat.ofDigits_append, Nat.ofDigits_digits, hlen2, hh0]
    rw [hv]
    have h2n : 2 * n ≤ 2 * w0 + 10 ^ (e0 + 1) * h0 := by
      have : 10 ^ (e0 + 1) * h0 = 10 * (10 ^ e0 * h0) := by rw [pow_succ]; ring
      omega
    apply IsGreatest.csSup_eq
    refine ⟨Or.inr ⟨[], L0 ++ [d], H0, by simp [hd0], by simp, ?_, 2 * w0, Or.inl (by rw [hw0]), ?_⟩, ?_⟩
    · simp; omega
    · rw [List.nil_append, hv]
    · intro m hm
      rcases hstep m hm with h | ⟨L, M, H, hd, t, ht, rfl⟩
      · omega
      by_cases hsm : 2 * Nat.ofDigits 10 M < 10 ^ M.length
      · exact (OMA.A323288.boundB n L M H hd t ht hsm).trans h2n
      -- a carry: the substring must reach past `L0`
      have hpre1 : L ++ M <+: Nat.digits 10 n := ⟨H, hd.symm⟩
      have hpre2 : L0 <+: Nat.digits 10 n := ⟨d :: H0, hd0.symm⟩
      have hlong : L0.length + 1 ≤ (L ++ M).length := by
        by_contra hc
        have hp := List.prefix_of_prefix_length_le hpre1 hpre2 (by omega)
        have hlt := OMA.A323288.twice_lt (L ++ M) (fun x hx => hL0 x (hp.subset hx))
        rw [Nat.ofDigits_append, List.length_append, pow_add] at hlt
        apply hsm
        have : 10 ^ L.length * (2 * Nat.ofDigits 10 M) < 10 ^ L.length * 10 ^ M.length := by
          have := Nat.zero_le (Nat.ofDigits 10 L)
          linarith
        exact Nat.lt_of_mul_lt_mul_left this
      have hpre3 : L0 ++ [d] <+: Nat.digits 10 n := ⟨H0, hdig.symm⟩
      obtain ⟨R, hR⟩ := List.prefix_of_prefix_length_le hpre3 hpre1 (by simpa using hlong)
      have hH0 : H0 = R ++ H := by
        have : (L0 ++ [d]) ++ H0 = (L0 ++ [d]) ++ (R ++ H) := by
          rw [← hdig, hd, ← hR, List.append_assoc]
        exact List.append_cancel_left this
      have hA := OMA.A323288.boundA n L M H hd t ht
      have hw : Nat.ofDigits 10 L + 10 ^ L.length * Nat.ofDigits 10 M =
          w0 + 10 ^ e0 * Nat.ofDigits 10 R := by
        rw [← Nat.ofDigits_append, ← hR, Nat.ofDigits_append, hw0]; simp [← he0]
      have hlenR : L.length + M.length = e0 + R.length := by
        have := congrArg List.length hR; simp at this; omega
      have hh0' : h0 = Nat.ofDigits 10 R + 10 ^ R.length * Nat.ofDigits 10 H := by
        rw [← hh0, hH0, Nat.ofDigits_append]
      rw [hw, hlenR] at hA
      refine hA.trans ?_
      rw [hh0']
      have e1 : 10 ^ (e0 + R.length + 1) = 10 ^ (e0 + 1) * 10 ^ R.length := by
        rw [← pow_add]; ring_nf
      have e2 : 10 ^ (e0 + 1) = 10 * 10 ^ e0 := by rw [pow_succ]; ring
      rw [e1, e2]
      have := Nat.zero_le (10 ^ e0 * Nat.ofDigits 10 R)
      nlinarith
