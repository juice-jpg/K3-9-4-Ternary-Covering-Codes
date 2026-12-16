import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck022OKc3168 : Span terminate 3168 3192:=spanProof terminate 3168 24 (by decide +kernel)
theorem OysterDeck022OKc3192 : Span terminate 3192 3216:=spanProof terminate 3192 24 (by decide +kernel)
theorem OysterDeck022OKc3216 : Span terminate 3216 3240:=spanProof terminate 3216 24 (by decide +kernel)
theorem OysterDeck022OKc3240 : Span terminate 3240 3264:=spanProof terminate 3240 24 (by decide +kernel)
theorem OysterDeck022OKc3264 : Span terminate 3264 3288:=spanProof terminate 3264 24 (by decide +kernel)
theorem OysterDeck022OKc3288 : Span terminate 3288 3312:=spanProof terminate 3288 24 (by decide +kernel)
theorem OysterDeck022OK : Span terminate 3168 3312:=(spanJoin (spanJoin OysterDeck022OKc3168 (spanJoin OysterDeck022OKc3192 OysterDeck022OKc3216)) (spanJoin OysterDeck022OKc3240 (spanJoin OysterDeck022OKc3264 OysterDeck022OKc3288)))
end K3.Oyster
