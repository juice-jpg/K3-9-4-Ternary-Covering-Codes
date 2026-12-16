import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck028OKc4032 : Span terminate 4032 4056:=spanProof terminate 4032 24 (by decide +kernel)
theorem OysterDeck028OKc4056 : Span terminate 4056 4080:=spanProof terminate 4056 24 (by decide +kernel)
theorem OysterDeck028OKc4080 : Span terminate 4080 4104:=spanProof terminate 4080 24 (by decide +kernel)
theorem OysterDeck028OKc4104 : Span terminate 4104 4128:=spanProof terminate 4104 24 (by decide +kernel)
theorem OysterDeck028OKc4128 : Span terminate 4128 4152:=spanProof terminate 4128 24 (by decide +kernel)
theorem OysterDeck028OKc4152 : Span terminate 4152 4176:=spanProof terminate 4152 24 (by decide +kernel)
theorem OysterDeck028OK : Span terminate 4032 4176:=(spanJoin (spanJoin OysterDeck028OKc4032 (spanJoin OysterDeck028OKc4056 OysterDeck028OKc4080)) (spanJoin OysterDeck028OKc4104 (spanJoin OysterDeck028OKc4128 OysterDeck028OKc4152)))
end K3.Oyster
